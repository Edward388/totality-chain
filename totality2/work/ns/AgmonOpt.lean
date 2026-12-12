/-
  ns/AgmonOpt.lean — T37 cycle 139: the optimised Agmon inequality, square-root free.

  Lean 4 core plus ns/Agmon, ns/Riccati (le_sq, le_add, le_mul_left), lib/RingTac. If X² ≤ a·k·Z + b·P·w with
  (k + 1)w = 1, and k is chosen with k²Z ≤ P ≤ (k + 1)²Z (k ≈ √(P/Z)), then
      (X²)² ≤ 2(a² + b²) · Z · P          i.e. ‖u‖_∞⁴ ≤ C ‖∇u‖² ‖Δu‖²   (Z = ‖∇u‖², P = ‖Δu‖²)
-/
import ns.Agmon

namespace AgmonOpt
open DetChain NSChain LibRing SumCS

variable {R : Type} (K : CRing R)

theorem opt (P : Cone K) (X a b k w Z Pp : R) (hX : P.nn (sq K X))
    (hZ : P.nn Z) (hP : P.nn Pp)
    (hkw : K.mul (K.add k K.one) w = K.one)
    (h1 : Le K P (K.mul (K.mul k k) Z) Pp) (h2 : Le K P Pp (K.mul (K.mul (K.add k K.one) (K.add k K.one)) Z))
    (hXb : Le K P (sq K X) (K.add (K.mul a (K.mul k Z)) (K.mul b (K.mul Pp w)))) :
    Le K P (K.mul (sq K X) (sq K X))
      (K.add (K.add (K.mul (K.mul a a) (K.mul Z Pp)) (K.mul (K.mul a a) (K.mul Z Pp)))
             (K.add (K.mul (K.mul b b) (K.mul Z Pp)) (K.mul (K.mul b b) (K.mul Z Pp)))) := by
  -- (X²)² ≤ (A + B)² ≤ 2A² + 2B²
  have s1 := Riccati.le_sq K P _ _ hX hXb
  have s2 := Agmon.sq_add_le K P (K.mul a (K.mul k Z)) (K.mul b (K.mul Pp w))
  -- A² = a²k²Z² ≤ a² Z P
  have hA : Le K P (sq K (K.mul a (K.mul k Z))) (K.mul (K.mul a a) (K.mul Z Pp)) := by
    have m := Riccati.le_mul_left K P (K.mul (K.mul a a) Z) _ _ (P.nn_mul _ _ (P.nn_sq a) hZ) h1
    have e : sq K (K.mul a (K.mul k Z)) = K.mul (K.mul (K.mul a a) Z) (K.mul (K.mul k k) Z) := by unfold sq; lib_ring
    rw [e]; refine le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, by lib_ring⟩
  -- B² = b²P²w² ≤ b² Z P   since P w² ≤ (k+1)² Z w² = Z
  have hB : Le K P (sq K (K.mul b (K.mul Pp w))) (K.mul (K.mul b b) (K.mul Z Pp)) := by
    have m := Riccati.le_mul_left K P (K.mul (K.mul (K.mul b b) Pp) (K.mul w w)) _ _
      (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_sq b) hP) (P.nn_sq w)) h2
    have e : sq K (K.mul b (K.mul Pp w)) = K.mul (K.mul (K.mul (K.mul b b) Pp) (K.mul w w)) Pp := by unfold sq; lib_ring
    have e2 : K.mul (K.mul (K.mul (K.mul b b) Pp) (K.mul w w)) (K.mul (K.mul (K.add k K.one) (K.add k K.one)) Z)
        = K.mul (K.mul b b) (K.mul Z Pp) := by
      rw [show K.mul (K.mul (K.mul (K.mul b b) Pp) (K.mul w w)) (K.mul (K.mul (K.add k K.one) (K.add k K.one)) Z)
          = K.mul (K.mul (K.mul b b) (K.mul Z Pp)) (K.mul (K.mul (K.add k K.one) w) (K.mul (K.add k K.one) w)) by lib_ring,
        hkw]; lib_ring
    rw [e, ← e2]; exact m
  refine le_trans' K P _ _ _ s1 (le_trans' K P _ _ _ s2 ?_)
  exact Riccati.le_add K P _ _ _ _ (Riccati.le_add K P _ _ _ _ hA hA) (Riccati.le_add K P _ _ _ _ hB hB)

end AgmonOpt

#print axioms AgmonOpt.opt
