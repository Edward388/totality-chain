/-
  ns/YoungStep.lean — T37 cycle 155: dissipation absorbs the stretching term, Serrin form of the step.

  Lean 4 core plus lib/Gronwall (le), lib/RingTac. With r² = Z = ‖∇u‖², s² = P = ‖Δu‖², X = ‖u‖_∞ and the
  stretching bound c X r s, the enstrophy step
      Z' ≤ Z + h (c X r s − ν s²)
  gives, by (ν s − c X r)² ≥ 0 (Young without division),
      2ν Z' ≤ (2ν + h c² X²) Z ,
  i.e. Z' ≤ (1 + a) Z with a = h c² X² / (2ν): the step of SerrinDiscrete / SerrinSum, a_k ∝ ‖u_k‖²_∞.
-/
import lib.Gronwall

namespace YoungStep
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

theorem young_step (Z Z' h c X r s ν : R) (hh : P.nn h) (hν : P.nn ν) (hr : K.mul r r = Z)
    (step : le K P Z' (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) r) s) (K.mul ν (K.mul s s)))))) :
    le K P (K.mul (K.add ν ν) Z') (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z) := by
  unfold le at step ⊢
  rw [← hr] at step ⊢
  rw [show sub K (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) (K.mul r r)) (K.mul (K.add ν ν) Z')
      = K.add (K.add (K.mul (K.add ν ν)
              (sub K (K.add (K.mul r r) (K.mul h (sub K (K.mul (K.mul (K.mul c X) r) s) (K.mul ν (K.mul s s))))) Z'))
            (K.mul h (K.mul (sub K (K.mul ν s) (K.mul (K.mul c X) r)) (sub K (K.mul ν s) (K.mul (K.mul c X) r)))))
          (K.mul h (K.mul (K.mul ν s) (K.mul ν s))) by lib_ring]
  exact P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ hν hν) step) (P.nn_mul _ _ hh (P.nn_sq _)))
    (P.nn_mul _ _ hh (P.nn_sq _))

end YoungStep

#print axioms YoungStep.young_step
