/-
  lib/PlqCount.lean — T46 shared library: counting tools for lists of plaquettes, towards the hypotheses of lib/DobGauge.
    ND           a list without repetitions
    sc c ps      Σ_(p in ps) c(p)
    sc_le        c ≤ 1 and every p in ps with c(p) ≠ 0 lies in Q  ->  sc c ps ≤ |Q|
    sc_one       c ≤ 1 and at most one p in ps with c(p) ≠ 0  ->  sc c ps ≤ 1
    cnt_nd       a link occurs at most once in a list without repetitions
    cne_sum      Σ_(j < L, j ≠ i) (multiplicity of j in S) ≤ number of entries of S different from i
    col_nf       if the supports have at most w + 1 entries and i occurs at most once in each, then
                 Σ_(j < L) mm j i ≤ w * (number of factors that contain i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobGauge

namespace LibPlqCount
open LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobGibbs LibDobPair LibDobScan LibDobFac

/-! ## Lists without repetitions -/

def ND {A : Type} : List A → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ ND l

def sc {A : Type} (c : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => c a + sc c l

theorem pick {A : Type} (p : A) : ∀ Q : List A, p ∈ Q → ∃ Q' : List A, Q.length = Q'.length + 1 ∧ ∀ x, x ∈ Q → x = p ∨ x ∈ Q'
  | [], h => nomatch h
  | a :: Q, h => by
    cases h with
    | head => exact ⟨Q, rfl, fun x hx => by
        cases hx with
        | head => exact Or.inl rfl
        | tail _ t => exact Or.inr t⟩
    | tail _ t =>
      obtain ⟨Q', e, f⟩ := pick p Q t
      refine ⟨a :: Q', congrArg (· + 1) e, fun x hx => ?_⟩
      cases hx with
      | head => exact Or.inr (List.Mem.head _)
      | tail _ t => exact (f x t).elim Or.inl (fun m => Or.inr (List.Mem.tail _ m))

/-- **Counting by an explicit list.** -/
theorem sc_le {A : Type} (c : A → Nat) (h1 : ∀ p, c p ≤ 1) : ∀ (ps Q : List A), ND ps → (∀ p, p ∈ ps → c p ≠ 0 → p ∈ Q) → sc c ps ≤ Q.length
  | [], _, _, _ => Nat.zero_le _
  | p :: ps, Q, nd, h => by
    show c p + sc c ps ≤ Q.length
    cases hc : c p with
    | zero => rw [Nat.zero_add]; exact sc_le c h1 ps Q nd.2 (fun q m => h q (List.Mem.tail _ m))
    | succ k =>
      have ne : c p ≠ 0 := fun z => nomatch (hc.symm.trans z)
      obtain ⟨Q', e, f⟩ := pick p Q (h p (List.Mem.head _) ne)
      have k0 : k + 1 ≤ 1 := by rw [← hc]; exact h1 p
      have ih := sc_le c h1 ps Q' nd.2 (fun q m z => (f q (h q (List.Mem.tail _ m) z)).elim (fun t => absurd (by rw [← t]; exact m) nd.1) id)
      rw [e]
      exact Nat.le_trans (Nat.add_le_add k0 ih) (Nat.le_of_eq (Nat.add_comm 1 _))

theorem sc_zero {A : Type} (c : A → Nat) : ∀ ps : List A, (∀ p, p ∈ ps → c p = 0) → sc c ps = 0
  | [], _ => rfl
  | p :: ps, h => by show c p + sc c ps = 0; rw [h p (List.Mem.head _), sc_zero c ps (fun q m => h q (List.Mem.tail _ m))]

/-- **Uniqueness gives at most one.** -/
theorem sc_one {A : Type} (c : A → Nat) : ∀ ps : List A, ND ps → (∀ p, p ∈ ps → c p ≤ 1) →
    (∀ p q, p ∈ ps → q ∈ ps → c p ≠ 0 → c q ≠ 0 → p = q) → sc c ps ≤ 1
  | [], _, _, _ => Nat.zero_le 1
  | p :: ps, nd, h1, h => by
    show c p + sc c ps ≤ 1
    cases hc : c p with
    | zero => rw [Nat.zero_add]; exact sc_one c ps nd.2 (fun q m => h1 q (List.Mem.tail _ m)) (fun q q' m m' => h q q' (List.Mem.tail _ m) (List.Mem.tail _ m'))
    | succ k =>
      have ne : c p ≠ 0 := fun z => nomatch (hc.symm.trans z)
      have z : sc c ps = 0 := sc_zero c ps (fun q m => by
        cases hq : c q with
        | zero => rfl
        | succ r => exact absurd (by rw [h p q (List.Mem.head _) (List.Mem.tail _ m) ne (fun z => nomatch (hq.symm.trans z))]; exact m) nd.1)
      rw [z, ← hc]; exact h1 p (List.Mem.head _)

/-- Either the count vanishes or there is a member that counts. -/
theorem sc_or {A : Type} (c : A → Nat) : ∀ ps : List A, sc c ps = 0 ∨ ∃ p, p ∈ ps ∧ c p ≠ 0
  | [] => Or.inl rfl
  | p :: ps => by
    cases hc : c p with
    | succ k => exact Or.inr ⟨p, List.Mem.head _, fun z => nomatch (hc.symm.trans z)⟩
    | zero =>
      cases sc_or c ps with
      | inl h => exact Or.inl (by show c p + sc c ps = 0; rw [hc, h])
      | inr h => obtain ⟨q, m, z⟩ := h; exact Or.inr ⟨q, List.Mem.tail _ m, z⟩

/-! ## Multiplicities of links -/

theorem cnt_mem (i : Nat) : ∀ S : List Nat, cnt i S ≠ 0 → i ∈ S
  | [], h => absurd rfl h
  | k :: S, h => by
    cases dl_or i k with
    | inr q => rw [dl_eq i k q]; exact List.Mem.head _
    | inl q => exact List.Mem.tail _ (cnt_mem i S (fun z => h (by show dl i k + cnt i S = 0; rw [q, z])))

theorem cnt_nd (i : Nat) : ∀ S : List Nat, ND S → cnt i S ≤ 1
  | [], _ => Nat.zero_le 1
  | k :: S, nd => by
    show dl i k + cnt i S ≤ 1
    cases dl_or i k with
    | inl q => rw [q, Nat.zero_add]; exact cnt_nd i S nd.2
    | inr q =>
      have z : cnt i S = 0 := by
        cases hc : cnt i S with
        | zero => rfl
        | succ r => exact absurd (by rw [dl_eq i k q]; exact cnt_mem i S (fun z => nomatch (hc.symm.trans z))) nd.1
      rw [q, z]; exact Nat.le_refl 1

/-- The number of entries different from i. -/
def cne (i : Nat) : List Nat → Nat
  | [] => 0
  | k :: S => (1 - dl k i) + cne i S

theorem cne_add (i : Nat) : ∀ S, cne i S + cnt i S = S.length
  | [] => rfl
  | k :: S => by
    have ih := cne_add i S
    show (1 - dl k i) + cne i S + (dl i k + cnt i S) = S.length + 1
    rw [← ih, dl_comm i k]
    cases dl_or k i with
    | inl q => rw [q]; show 1 + cne i S + (0 + cnt i S) = _; generalize cne i S = x; generalize cnt i S = y; lib_nat
    | inr q => rw [q]; show 0 + cne i S + (1 + cnt i S) = _; generalize cne i S = x; generalize cnt i S = y; lib_nat

theorem cne_sum (i L : Nat) : ∀ S, sg (fun j => (1 - dl j i) * cnt j S) L ≤ cne i S
  | [] => Nat.le_of_eq (sg_zero L)
  | k :: S => by
    have e : sg (fun j => (1 - dl j i) * cnt j (k :: S)) L = sg (fun j => (1 - dl j i) * dl j k) L + sg (fun j => (1 - dl j i) * cnt j S) L :=
      (sg_ext _ _ (fun j => Nat.left_distrib _ _ _) L).trans (sg_add _ _ L)
    rw [e]
    refine Nat.add_le_add ?_ (cne_sum i L S)
    cases dl_or k i with
    | inl q =>
      rw [q]
      refine Nat.le_trans (sg_le _ (fun j => dl j k) (fun j => ?_) L) (dl_col L k)
      refine Nat.le_trans (Nat.mul_le_mul (?_ : 1 - dl j i ≤ 1) (Nat.le_refl (dl j k))) (Nat.le_of_eq (Nat.one_mul _))
      cases dl_or j i with
      | inl t => rw [t]; exact Nat.le_refl 1
      | inr t => rw [t]; exact Nat.zero_le 1
    | inr q =>
      rw [dl_eq k i q]
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
      refine (sg_ext _ (fun _ => 0) (fun j => ?_) L).trans (sg_zero L)
      cases dl_or j k with
      | inl t => rw [t]
      | inr t => rw [t]

variable {X : Type}

/-- Conditions on the supports. -/
def Sm (i w : Nat) : List (List Nat × (List X → Nat)) → Prop
  | [] => True
  | (S, _) :: E => cnt i S ≤ 1 ∧ S.length ≤ w + 1 ∧ Sm i w E

/-- **The number of neighbours from the number of factors.** -/
theorem col_nf (i w L : Nat) : ∀ E : List (List Nat × (List X → Nat)), Sm i w E → sg (fun j => mm E j i) L ≤ w * nf i E
  | [], _ => Nat.le_trans (Nat.le_of_eq ((sg_ext _ (fun _ => 0) (fun _ => Nat.mul_zero _) L).trans (sg_zero L))) (Nat.zero_le _)
  | (S, ψ) :: E, h => by
    have ih := col_nf i w L E h.2.2
    have e : sg (fun j => mm ((S, ψ) :: E) j i) L = cnt i S * sg (fun j => (1 - dl j i) * cnt j S) L + sg (fun j => mm E j i) L := by
      rw [← sg_mul, ← sg_add]
      exact sg_ext _ _ (fun j => by
        show (1 - dl j i) * (cnt i S * cnt j S + sh j i E) = cnt i S * ((1 - dl j i) * cnt j S) + (1 - dl j i) * sh j i E
        generalize 1 - dl j i = x; generalize cnt i S = y; generalize cnt j S = z; generalize sh j i E = t; lib_nat) L
    rw [e]
    match hc : cnt i S, h.1 with
    | 0, _ => simp only [nf, hc]; rw [Nat.zero_mul, Nat.zero_add]; exact ih
    | 1, _ =>
      simp only [nf, hc]
      rw [Nat.one_mul]
      have b : sg (fun j => (1 - dl j i) * cnt j S) L ≤ w := by
        refine Nat.le_trans (cne_sum i L S) (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq ?_) h.2.1))
        rw [← cne_add i S, hc]
      exact Nat.le_trans (Nat.add_le_add b ih) (Nat.le_of_eq (by generalize nf i E = x; lib_nat))
    | k + 2, p => exact absurd (Nat.le_of_succ_le_succ p) (Nat.not_succ_le_zero k)

end LibPlqCount

#print axioms LibPlqCount.pick
#print axioms LibPlqCount.sc_le
#print axioms LibPlqCount.sc_zero
#print axioms LibPlqCount.sc_one
#print axioms LibPlqCount.sc_or
#print axioms LibPlqCount.cnt_mem
#print axioms LibPlqCount.cnt_nd
#print axioms LibPlqCount.cne_add
#print axioms LibPlqCount.cne_sum
#print axioms LibPlqCount.col_nf
