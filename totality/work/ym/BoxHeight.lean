/-
  ym/BoxHeight — T27, cycle 91: the first coordinate as a height on the link indices of the box.
    allL n d k          all links (v, μ) of the box n^(k+2), μ < d
    hgt n d k i         Σ_{ℓ ∈ allL} [index ℓ = i] · v₀(ℓ)
    cnt_allL            each valid link occurs once in allL
    hgt_enc             hgt (index ℓ) = v₀(ℓ) for a valid link ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.HeightCert

namespace BoxHeight

open YMChain LatEnc LatList PlaqCert LoopCert CertIdx PlaqDot VertCnt PairSum FlatBd FlatPE S2cFinal AnimalSum

def allL (n d k : Nat) : List (List Nat × Nat) := bindL (verts n (k + 2)) (fun v => (upto d).map (fun μ => (v, μ)))

def sumLk (f : List Nat × Nat → Nat) : List (List Nat × Nat) → Nat
  | [] => 0
  | x :: l => f x + sumLk f l

def hgt (n d k i : Nat) : Nat := sumLk (fun ℓ => if (enc n d ℓ == i) = true then c0 ℓ.1 else 0) (allL n d k)

theorem cnt_bindV {A : Type} (p : A → Bool) (F : List Nat → List A) : ∀ l : List (List Nat),
    cntL p (bindL l F) = sumV (fun v => cntL p (F v)) l
  | [] => rfl
  | v :: l => by
    show cntL p (F v ++ bindL l F) = cntL p (F v) + sumV (fun v => cntL p (F v)) l
    rw [cntL_append, cnt_bindV p F l]

theorem cnt_allL (n d k : Nat) (ℓ : List Nat × Nat) (hℓ : validL n d (k + 2) ℓ) : cntL (fun m => lpeq m ℓ) (allL n d k) = 1 := by
  show cntL _ (bindL (verts n (k + 2)) (fun v => (upto d).map (fun μ => (v, μ)))) = 1
  rw [cnt_bindV]
  have inner : ∀ v, cntL (fun m => lpeq m ℓ) ((upto d).map (fun μ => (v, μ))) = ib (lbeq v ℓ.1) := by
    intro v
    rw [cntL_map]
    show cntL (fun μ => lbeq v ℓ.1 && (μ == ℓ.2)) (upto d) = ib (lbeq v ℓ.1)
    cases lbeq v ℓ.1
    · exact cntL_false _ (fun _ => rfl) _
    · rw [cnt_line.cntL_ext_mem' (fun μ => true && (μ == ℓ.2)) (fun μ => μ == ℓ.2) (upto d) (fun μ => by cases (μ == ℓ.2) <;> rfl),
        cnt_upto_eq ℓ.2 d hℓ.2.2]; rfl
  rw [sumV_ext _ _ inner, sumV_ib]
  have hm := mem_verts n (k + 2) ℓ.1 hℓ.1 hℓ.2.1
  exact Nat.le_antisymm (cnt_verts n (k + 2) ℓ.1) (FlatCnt.cnt_pos_of_mem (fun v => lbeq v ℓ.1) ℓ.1 (lbeq_refl _) _ hm)

theorem allL_valid (n d k : Nat) (m : List Nat × Nat) (hm : memL m (allL n d k)) : validL n d (k + 2) m := by
  obtain ⟨v, hv, hm'⟩ := mem_bindL_inv _ m _ hm
  obtain ⟨μ, hμ, e⟩ := mem_map_inv _ m _ hm'
  rw [← e]
  have r := verts_valid n (k + 2) v hv
  exact ⟨r.1, r.2, upto_lt d μ hμ⟩

theorem sumLk_eq (f : List Nat × Nat → Nat) (ℓ : List Nat × Nat) (c : Nat) :
    ∀ l : List (List Nat × Nat), (∀ m, memL m l → f m = if lpeq m ℓ = true then c else 0) → sumLk f l = c * cntL (fun m => lpeq m ℓ) l
  | [], _ => (Nat.mul_zero c).symm
  | m :: l, h => by
    show f m + sumLk f l = c * ((if lpeq m ℓ = true then 1 else 0) + cntL _ l)
    rw [h m (Or.inl rfl), sumLk_eq f ℓ c l (fun x hx => h x (Or.inr hx))]
    cases lpeq m ℓ
    · show 0 + c * cntL _ l = c * (0 + cntL _ l); rw [Nat.zero_add, Nat.zero_add]
    · show c + c * cntL _ l = c * (1 + cntL _ l); lib_nat

/-- **The height of the index of a valid link is the first coordinate of its vertex.** -/
theorem hgt_enc (n d k : Nat) (ℓ : List Nat × Nat) (hℓ : validL n d (k + 2) ℓ) : hgt n d k (enc n d ℓ) = c0 ℓ.1 := by
  show sumLk _ (allL n d k) = c0 ℓ.1
  rw [sumLk_eq _ ℓ (c0 ℓ.1) _ (fun m hm => by
    rw [conv n d k m ℓ (allL_valid n d k m hm) hℓ]
    cases hl : lpeq m ℓ
    · rfl
    · show c0 m.1 = c0 ℓ.1
      rw [lbeq_eq _ _ (AnimalTouch.and_l _ _ hl)]),
    cnt_allL n d k ℓ hℓ, Nat.mul_one]

end BoxHeight

#print axioms BoxHeight.allL
#print axioms BoxHeight.sumLk
#print axioms BoxHeight.hgt
#print axioms BoxHeight.cnt_bindV
#print axioms BoxHeight.cnt_allL
#print axioms BoxHeight.allL_valid
#print axioms BoxHeight.sumLk_eq
#print axioms BoxHeight.hgt_enc
