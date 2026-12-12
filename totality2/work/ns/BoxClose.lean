/-
  ns/BoxClose.lean — T37 cycle 1740 (goal G852c): two values in the same box of a δ-grid are δ-close.
  Over any cone: if L ≤ x ≤ L + δ and L ≤ y ≤ L + δ then (x − y)² ≤ δ² (since δ − (x − y) ≥ 0 and
  δ + (x − y) ≥ 0, their product δ² − (x − y)² is ≥ 0). With PigeonVec: two truncations whose quantised
  coordinates agree are δ-close in every coordinate. Lean 4 core, hand proofs, no axioms.
-/
import NSChain
import lib.RingTac

namespace BoxClose
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem box_close (L δ x y : R) (hx1 : Le K P L x) (hx2 : Le K P x (K.add L δ))
    (hy1 : Le K P L y) (hy2 : Le K P y (K.add L δ)) :
    Le K P (K.mul (sub K x y) (sub K x y)) (K.mul δ δ) := by
  cases hx1 with
  | intro a ha =>
    cases hx2 with
    | intro b hb =>
      cases hy1 with
      | intro c hc =>
        cases hy2 with
        | intro d hd =>
          -- x = L + a, L + δ = x + b, y = L + c, L + δ = y + d
          -- δ − (x − y) = b + c,  δ + (x − y) = a + d
          refine ⟨K.mul (K.add b c) (K.add a d), P.nn_mul _ _ (P.nn_add _ _ hb.1 hc.1) (P.nn_add _ _ ha.1 hd.1), ?_⟩
          have ex : x = K.add L a := ha.2.symm
          have ey : y = K.add L c := hc.2.symm
          have eδ : δ = K.add a b := by
            have h := hb.2
            rw [ex] at h
            have : δ = K.add (K.add L δ) (K.neg L) := by lib_ring
            rw [this, ← h]; lib_ring
          have ed : d = K.add (K.add a b) (K.neg c) := by
            have h := hd.2
            rw [ey, eδ] at h
            have : d = K.add (K.add (K.add L c) d) (K.add (K.neg L) (K.neg c)) := by lib_ring
            rw [this, h]; lib_ring
          rw [ex, ey, eδ, ed]
          lib_ring

end Gen
end BoxClose

#print axioms BoxClose.box_close
