/-
  bsd/DescInd.lean — T39 goal G906a4-3c (frame): infinite descent on a natural-number measure. If every "bad" object
  of measure above B has a bad object of strictly smaller measure, then some bad object has measure at most B.
  For the congruent number curves: objects = rational points outside 2E(Q) + E[2] (or of odd order), measure = the
  naive height H² (bsd/DescCase, DescComb.desc_M give the strict drop above K), and the finite box H² ≤ K is then
  checked by rfl.
    desc_aux    induction on a bound N ≥ μ P
    desc_ind    the descent principle
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace DescInd

theorem desc_aux {α : Type} (μ : α → Nat) (Bad : α → Prop) (B : Nat)
    (step : ∀ P, Bad P → B < μ P → ∃ R, Bad R ∧ μ R < μ P) :
    ∀ N, ∀ P, μ P ≤ N → Bad P → ∃ Q, Bad Q ∧ μ Q ≤ B
  | 0, P, h, hP => ⟨P, hP, Nat.le_trans h (Nat.zero_le B)⟩
  | N + 1, P, h, hP =>
    match Nat.lt_or_ge B (μ P) with
    | Or.inl hl =>
      match step P hP hl with
      | ⟨R, hR, hlt⟩ => desc_aux μ Bad B step N R (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h)) hR
    | Or.inr hge => ⟨P, hP, hge⟩

/-- **Infinite descent.** -/
theorem desc_ind {α : Type} (μ : α → Nat) (Bad : α → Prop) (B : Nat)
    (step : ∀ P, Bad P → B < μ P → ∃ R, Bad R ∧ μ R < μ P) (P : α) (hP : Bad P) : ∃ Q, Bad Q ∧ μ Q ≤ B :=
  desc_aux μ Bad B step (μ P) P (Nat.le_refl _) hP

/-- **Descent to the empty box**: if no bad object has measure ≤ B, there is no bad object at all. -/
theorem no_bad {α : Type} (μ : α → Nat) (Bad : α → Prop) (B : Nat)
    (step : ∀ P, Bad P → B < μ P → ∃ R, Bad R ∧ μ R < μ P) (box : ∀ Q, Bad Q → μ Q ≤ B → False) (P : α) :
    ¬ Bad P := fun hP =>
  match desc_ind μ Bad B step P hP with
  | ⟨Q, hQ, hle⟩ => box Q hQ hle

end DescInd

#print axioms DescInd.desc_aux
#print axioms DescInd.desc_ind
#print axioms DescInd.no_bad
