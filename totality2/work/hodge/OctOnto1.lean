/-
  hodge/OctOnto1.lean — HODGE goal HC-T1c-e1 (onto, upper half, all four quadrants): e.g. every Gaussian rational w with
  w₁, w₂ ≥ 0 and w₁ + w₂ ≤ 1 is hit exactly by the upper simplex [0, 1, 4] (vertices q = 1, i, 0):
    t = (w₂, 1 − w₁ − w₂) lies in Δ² and q(t) = w, so σ(t) = [1 : w].
    mem2, nnq_of, q1_hit, q1_in, in2, and the other quadrants q2_hit ([1,2,4]), q3_hit ([2,3,4]), q4_hit ([0,3,4])
  Lean 4 core plus hodge/AngleW. Proofs by hand.
-/
import hodge.AngleW

namespace OctOnto1
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem mem2 {x a b : Q} (h : x ∈ [a, b]) : x = a ∨ x = b := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h =>
    cases h with
    | head => exact Or.inr rfl
    | tail _ h => nomatch h

theorem nnq_of (x : Q) (h : ratPos.nn x) : NNQ x := by
  apply QLe.le_of_nn_sub
  have e : subQ x zeroQ = x := by
    show A x (N ratR.zero) = x
    lib_ring
  rw [e]; exact h

/-- **The first-quadrant point is hit exactly.** -/
theorem q1_hit (w : GQ) : qOf [0, 1, 4] [w.2, A ratR.one (N (A w.1 w.2))] = w := by
  apply pext
  · show A (M w.2 (A ratR.zero (N ratR.one))) (A (M (A ratR.one (N (A w.1 w.2))) (A ratR.zero (N ratR.one))) ratR.one) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M w.2 (A ratR.one (N ratR.zero))) (A (M (A ratR.one (N (A w.1 w.2))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- The parameter lies in the 2-simplex. -/
theorem q1_in (w : GQ) (h1 : ratPos.nn w.1) (h2 : ratPos.nn w.2) (h3 : ratPos.nn (A ratR.one (N (A w.1 w.2)))) :
    InSimplex 2 [w.2, A ratR.one (N (A w.1 w.2))] := by
  refine ⟨rfl, fun x hx => ?_, ?_⟩
  · cases mem2 hx with
    | inl e => rw [e]; exact nnq_of _ h2
    | inr e => rw [e]; exact nnq_of _ h3
  · apply QLe.le_of_nn_sub
    have e : subQ oneQ (sumQL [w.2, A ratR.one (N (A w.1 w.2))]) = w.1 := by
      show A ratR.one (N (A (A ratR.zero w.2) (A ratR.one (N (A w.1 w.2))))) = w.1
      generalize w.1 = a
      generalize w.2 = b
      lib_ring
    rw [e]; exact h1

/-- A pair is in Δ² when both parts and the rest are nonnegative. -/
theorem in2 (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (hr : ratPos.nn (A ratR.one (N (A (A ratR.zero a) b)))) :
    InSimplex 2 [a, b] := by
  refine ⟨rfl, fun x hx => ?_, QLe.le_of_nn_sub hr⟩
  cases mem2 hx with
  | inl e => rw [e]; exact nnq_of _ ha
  | inr e => rw [e]; exact nnq_of _ hb

/-- Second quadrant (w₁ ≤ 0 ≤ w₂): simplex [1, 2, 4], t = (−w₁, 1 + w₁ − w₂). -/
theorem q2_hit (w : GQ) : qOf [1, 2, 4] [N w.1, A ratR.one (N (A (N w.1) w.2))] = w := by
  apply pext
  · show A (M (N w.1) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (N (A (N w.1) w.2))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.1) (A ratR.zero (N ratR.one)))
        (A (M (A ratR.one (N (A (N w.1) w.2))) (A ratR.zero (N ratR.one))) ratR.one) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- Third quadrant (w₁, w₂ ≤ 0): simplex [2, 3, 4], t = (−w₂, 1 + w₁ + w₂). -/
theorem q3_hit (w : GQ) : qOf [2, 3, 4] [N w.2, A ratR.one (A w.1 w.2)] = w := by
  apply pext
  · show A (M (N w.2) (A ratR.zero (N (N ratR.one))))
        (A (M (A ratR.one (A w.1 w.2)) (A ratR.zero (N (N ratR.one)))) (N ratR.one)) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.2) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (A w.1 w.2)) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

/-- Fourth quadrant (w₂ ≤ 0 ≤ w₁): simplex [0, 3, 4], t = (−w₂, 1 − w₁ + w₂). -/
theorem q4_hit (w : GQ) : qOf [0, 3, 4] [N w.2, A ratR.one (N (A w.1 (N w.2)))] = w := by
  apply pext
  · show A (M (N w.2) (A ratR.zero (N ratR.one)))
        (A (M (A ratR.one (N (A w.1 (N w.2)))) (A ratR.zero (N ratR.one))) ratR.one) = w.1
    generalize w.1 = a
    generalize w.2 = b
    lib_ring
  · show A (M (N w.2) (A (N ratR.one) (N ratR.zero)))
        (A (M (A ratR.one (N (A w.1 (N w.2)))) (A ratR.zero (N ratR.zero))) ratR.zero) = w.2
    generalize w.1 = a
    generalize w.2 = b
    lib_ring

end OctOnto1

#print axioms OctOnto1.mem2
#print axioms OctOnto1.nnq_of
#print axioms OctOnto1.q1_hit
#print axioms OctOnto1.q1_in
#print axioms OctOnto1.in2
#print axioms OctOnto1.q2_hit
#print axioms OctOnto1.q3_hit
#print axioms OctOnto1.q4_hit
