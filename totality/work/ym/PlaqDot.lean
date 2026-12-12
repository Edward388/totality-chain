/-
  ym/PlaqDot — T27, cycle 63 (general R×T certificates, step 8): every plaquette pairs oddly with ≤ 1 certificate.
    plV n d k v μ ν     the dense plaquette (v, μ, ν): links (v, μ), (v + e_ν, μ), (v, ν), (v + e_μ, ν)
    validP              v of length k + 2, coordinates of v, v + e_μ, v + e_ν below n, μ < ν < d
    par4                parity of a sum of four indicators is odd ⇒ their xor is true
    plaq_odd            parity (dot (plV …) (fv i j)) = false ⇒ i = v₀, j = v₁
    fsL                 the RT certificate vectors (i < R, j < T)
    plaq_one            oddCnt (plV …) fsL ≤ 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LoopDot

namespace PlaqDot

open YMChain StrongZ2 LatEnc LatList PlaqCert LoopCert CertIdx LoopDot SparseDot S2cFinal AnimalSum AnimalDeg MinArea

def plL (v : List Nat) (μ ν : Nat) : List (List Nat × Nat) := [(v, μ), (shiftC v ν, μ), (v, ν), (shiftC v μ, ν)]

def plV (n d k : Nat) (v : List Nat) (μ ν : Nat) : List Nat := indV 0 (Lt n d k) ((plL v μ ν).map (enc n d))

def validP (n d k : Nat) (v : List Nat) (μ ν : Nat) : Prop :=
  v.length = k + 2 ∧ allLt n v ∧ allLt n (shiftC v μ) ∧ allLt n (shiftC v ν) ∧ μ + 1 ≤ ν ∧ ν + 1 ≤ d

theorem len_shift : ∀ (v : List Nat) (m : Nat), (shiftC v m).length = v.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: v, m + 1 => congrArg Nat.succ (len_shift v m)

theorem plL_valid (n d k : Nat) (v : List Nat) (μ ν : Nat) (h : validP n d k v μ ν) :
    ∀ ℓ, memL ℓ (plL v μ ν) → validL n d (k + 2) ℓ := by
  obtain ⟨hl, hv, hμ, hν, hμν, hνd⟩ := h
  have hμd : μ + 1 ≤ d := Nat.le_trans (Nat.le_succ_of_le hμν) hνd
  intro ℓ hℓ
  rcases hℓ with e | e | e | e | e
  · rw [e]; exact ⟨hl, hv, hμd⟩
  · rw [e]; exact ⟨(len_shift v ν).trans hl, hν, hμd⟩
  · rw [e]; exact ⟨hl, hv, hνd⟩
  · rw [e]; exact ⟨(len_shift v μ).trans hl, hμ, hνd⟩
  · exact absurd e id

theorem par4 (b1 b2 b3 b4 : Bool)
    (h : parity ((if b1 = true then 1 else 0) + ((if b2 = true then 1 else 0) + ((if b3 = true then 1 else 0) +
      ((if b4 = true then 1 else 0) + 0)))) = false) : xor (xor b1 b2) (xor b3 b4) = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> first | rfl | exact absurd h (fun c => Bool.noConfusion c)

theorem plaq_odd (n d k R T i j : Nat) (v : List Nat) (μ ν : Nat) (hP : validP n d k v μ ν) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n)
    (hd : 2 ≤ d) (hi : i + 1 ≤ R) (hj : j + 1 ≤ T) (h : parity (dot (plV n d k v μ ν) (fv n d k i j)) = false) :
    i = c0 v ∧ j = c1 v := by
  have hv := plL_valid n d k v μ ν hP
  have hi' : i + 1 ≤ n := Nat.le_trans hi (Nat.le_of_succ_le hR)
  have hj' : j + 1 ≤ n := Nat.le_trans hj (Nat.le_of_succ_le hT)
  have e : dot (plV n d k v μ ν) (fv n d k i j) = cntL (fun l => certP i j l.1 l.2) (plL v μ ν) := by
    show dot (indV 0 (Lt n d k) ((plL v μ ν).map (enc n d)))
      (fvV 0 (Lt n d k) (fun s => memB s ((certList n i j k).map (enc n d)))) = _
    rw [dot_sparse, cntP_map]
    exact cntL_ext_mem _ _ _ (fun ℓ hℓ => by
      show (memR 0 (Lt n d k) (enc n d ℓ) && memB (enc n d ℓ) ((certList n i j k).map (enc n d))) = certP i j ℓ.1 ℓ.2
      rw [memR_enc n d k ℓ (hv ℓ hℓ), memB_cert n d i j k hi' hj' hd ℓ (hv ℓ hℓ)]; rfl)
  rw [e] at h
  have hx := par4 _ _ _ _ h
  have hne : v ≠ [] := fun c => by rw [c] at hP; exact nomatch hP.1
  obtain ⟨_, _, h0, h1⟩ := pl_odd i j v hne μ ν hP.2.2.2.2.1 hx
  exact ⟨h0.symm, h1.symm⟩

def fsL (n d k R T : Nat) : List (List Nat) := bindL (upto R) (fun i => (upto T).map (fun j => fv n d k i j))

def sumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + sumL f l

theorem oddCnt_append (q : List Nat) : ∀ a b : List (List Nat), oddCnt q (a ++ b) = oddCnt q a + oddCnt q b
  | [], b => (Nat.zero_add _).symm
  | f :: a, b => by
    show (if parity (dot q f) = false then 1 else 0) + oddCnt q (a ++ b) = ((if parity (dot q f) = false then 1 else 0) + oddCnt q a) + oddCnt q b
    rw [oddCnt_append q a b, Nat.add_assoc]

theorem oddCnt_map (q : List Nat) (g : Nat → List Nat) : ∀ l : List Nat,
    oddCnt q (l.map g) = cntL (fun x => !(parity (dot q (g x)))) l
  | [] => rfl
  | x :: l => by
    show (if parity (dot q (g x)) = false then 1 else 0) + oddCnt q (l.map g) =
      (if (!(parity (dot q (g x)))) = true then 1 else 0) + cntL (fun x => !(parity (dot q (g x)))) l
    rw [oddCnt_map q g l]
    cases parity (dot q (g x)) <;> rfl

theorem oddCnt_bind (q : List Nat) (F : Nat → List (List Nat)) : ∀ l : List Nat,
    oddCnt q (bindL l F) = sumL (fun i => oddCnt q (F i)) l
  | [] => rfl
  | i :: l => by
    show oddCnt q (F i ++ bindL l F) = oddCnt q (F i) + sumL (fun i => oddCnt q (F i)) l
    rw [oddCnt_append, oddCnt_bind q F l]

theorem cntL_mono {A : Type} (p r : A → Bool) (h : ∀ a, p a = true → r a = true) : ∀ l : List A, cntL p l ≤ cntL r l
  | [] => Nat.le_refl 0
  | a :: l => by
    show (if p a = true then 1 else 0) + cntL p l ≤ (if r a = true then 1 else 0) + cntL r l
    apply Nat.add_le_add _ (cntL_mono p r h l)
    by_cases hp : p a = true
    · rw [FiniteRecChain.ite_pos' _ _ hp, FiniteRecChain.ite_pos' _ _ (h a hp)]; exact Nat.le_refl 1
    · rw [FiniteRecChain.ite_neg' _ _ hp]; exact Nat.zero_le _

theorem cnt_upto_le (b : Nat) (T : Nat) : cntL (fun y => y == b) (upto T) ≤ 1 := by
  rcases Nat.lt_or_ge b T with l | g
  · rw [cnt_upto_eq b T l]; exact Nat.le_refl 1
  · rw [cnt_upto_zero b T g]; exact Nat.zero_le 1

theorem sumL_mono (f g : Nat → Nat) (h : ∀ a, f a ≤ g a) : ∀ l, sumL f l ≤ sumL g l
  | [] => Nat.le_refl 0
  | a :: l => Nat.add_le_add (h a) (sumL_mono f g h l)

theorem sumL_ind (a : Nat) : ∀ l, sumL (fun i => if (i == a) = true then 1 else 0) l = cntL (fun i => i == a) l
  | [] => rfl
  | i :: l => by
    show (if (i == a) = true then 1 else 0) + sumL _ l = (if (i == a) = true then 1 else 0) + cntL _ l
    rw [sumL_ind a l]

theorem cntL_mono_mem {A : Type} (p r : A → Bool) : ∀ l : List A, (∀ a, memL a l → p a = true → r a = true) → cntL p l ≤ cntL r l
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    show (if p a = true then 1 else 0) + cntL p l ≤ (if r a = true then 1 else 0) + cntL r l
    apply Nat.add_le_add _ (cntL_mono_mem p r l (fun b hb => h b (Or.inr hb)))
    by_cases hp : p a = true
    · rw [FiniteRecChain.ite_pos' _ _ hp, FiniteRecChain.ite_pos' _ _ (h a (Or.inl rfl) hp)]; exact Nat.le_refl 1
    · rw [FiniteRecChain.ite_neg' _ _ hp]; exact Nat.zero_le _

theorem sumL_mono_mem (f g : Nat → Nat) : ∀ l, (∀ a, memL a l → f a ≤ g a) → sumL f l ≤ sumL g l
  | [], _ => Nat.le_refl 0
  | a :: l, h => Nat.add_le_add (h a (Or.inl rfl)) (sumL_mono_mem f g l (fun b hb => h b (Or.inr hb)))

theorem odd_of (b : Bool) (h : (!b) = true) : b = false := by cases b <;> first | rfl | exact absurd h (fun c => Bool.noConfusion c)

/-- **Each valid plaquette pairs oddly with at most one of the RT certificates.** -/
theorem plaq_one (n d k R T : Nat) (v : List Nat) (μ ν : Nat) (hP : validP n d k v μ ν) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n)
    (hd : 2 ≤ d) : oddCnt (plV n d k v μ ν) (fsL n d k R T) ≤ 1 := by
  show oddCnt _ (bindL (upto R) (fun i => (upto T).map (fun j => fv n d k i j))) ≤ 1
  rw [oddCnt_bind]
  have inner : ∀ i, memL i (upto R) →
      oddCnt (plV n d k v μ ν) ((upto T).map (fun j => fv n d k i j)) ≤ (if (i == c0 v) = true then 1 else 0) := by
    intro i hiR
    have hi := upto_lt R i hiR
    rw [oddCnt_map]
    by_cases hc : (i == c0 v) = true
    · rw [FiniteRecChain.ite_pos' _ _ hc]
      refine Nat.le_trans (cntL_mono_mem _ (fun y => y == c1 v) _ ?_) (cnt_upto_le _ T)
      intro j hjT hj
      have r := plaq_odd n d k R T i j v μ ν hP hR hT hd hi (upto_lt T j hjT) (odd_of _ hj)
      exact beq_of_eq _ _ r.2
    · rw [FiniteRecChain.ite_neg' _ _ hc]
      have z := cntL_mono_mem (fun x => !(parity (dot (plV n d k v μ ν) (fv n d k i x)))) (fun _ => false) (upto T)
        (fun j hjT hj => by
          have r := plaq_odd n d k R T i j v μ ν hP hR hT hd hi (upto_lt T j hjT) (odd_of _ hj)
          exact absurd (beq_of_eq _ _ r.1) hc)
      rw [cntL_false _ (fun _ => rfl)] at z
      exact z
  refine Nat.le_trans (sumL_mono_mem _ _ _ inner) ?_
  rw [sumL_ind]
  exact cnt_upto_le _ R

end PlaqDot

#print axioms PlaqDot.plL
#print axioms PlaqDot.plV
#print axioms PlaqDot.validP
#print axioms PlaqDot.len_shift
#print axioms PlaqDot.plL_valid
#print axioms PlaqDot.par4
#print axioms PlaqDot.plaq_odd
#print axioms PlaqDot.fsL
#print axioms PlaqDot.sumL
#print axioms PlaqDot.oddCnt_append
#print axioms PlaqDot.oddCnt_map
#print axioms PlaqDot.oddCnt_bind
#print axioms PlaqDot.cntL_mono
#print axioms PlaqDot.cnt_upto_le
#print axioms PlaqDot.sumL_mono
#print axioms PlaqDot.sumL_ind
#print axioms PlaqDot.cntL_mono_mem
#print axioms PlaqDot.sumL_mono_mem
#print axioms PlaqDot.odd_of
#print axioms PlaqDot.plaq_one
