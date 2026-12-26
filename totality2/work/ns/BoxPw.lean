/-
  ns/BoxPw.lean — T37 goal G795cnB2-S3c (the box has no repeated mode, in the form the lattice bound asks): every
  mode occurs at most once in box R (ns/BoxGood.box_cnt), hence box R is pairwise distinct, the hypothesis of
  ns/LatticeBound.lattice_bound (the sum of |k|_inf^(-4) over the box is at most 135, uniformly in R).
    cnt_tail     at most one occurrence in a :: l gives at most one in l
    pw_of_cnt    at most one occurrence of every mode gives a pairwise distinct list
    box_pw       box R is pairwise distinct
  Lean 4 core plus ns/BoxGood. Proofs by hand.
-/
import ns.BoxGood

namespace BoxPw
open LibRat GalerkinQ BoxGood

theorem cnt_tail (x a : K3) (l : List K3) (h : cntK x (a :: l) = 0 ∨ cntK x (a :: l) = 1) :
    cntK x l = 0 ∨ cntK x l = 1 := by
  cases (inferInstance : Decidable (a = x)) with
  | isTrue e =>
    have t : cntK x (a :: l) = cntK x l + 1 := FlatU.ite_t _ _ e
    rw [t] at h
    cases h with
    | inl h0 => exact Nat.noConfusion h0
    | inr h1 => exact Or.inl (Nat.succ.inj h1)
  | isFalse e =>
    have t : cntK x (a :: l) = cntK x l := FlatU.ite_f _ _ e
    rw [t] at h
    exact h

/-- **At most one occurrence of every mode gives a pairwise distinct list.** -/
theorem pw_of_cnt : ∀ l : List K3, (∀ x, cntK x l = 0 ∨ cntK x l = 1) → List.Pairwise (fun a b => a ≠ b) l
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    refine List.Pairwise.cons (fun y hy e => ?_) (pw_of_cnt l (fun x => cnt_tail x a l (h x)))
    rw [← e] at hy
    have t : cntK a (a :: l) = cntK a l + 1 := FlatU.ite_t _ _ rfl
    have ha := h a
    rw [t] at ha
    cases ha with
    | inl h0 => exact Nat.noConfusion h0
    | inr h1 => exact cnt_mem_ne a l hy (Nat.succ.inj h1)

/-- **box R is pairwise distinct.** -/
theorem box_pw (R : Nat) : List.Pairwise (fun a b => a ≠ b) (box R) := pw_of_cnt (box R) (box_cnt R)

end BoxPw

#print axioms BoxPw.cnt_tail
#print axioms BoxPw.pw_of_cnt
#print axioms BoxPw.box_pw
