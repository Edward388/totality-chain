/-
  ns/StepUnique.lean — T37 cycle 1229: the implicit-viscosity step is well defined, over an ordered field.
    step_unique   StepC h ν w a' a n, StepC h ν w b' a n, h, ν, w ≥ 0  ⇒  a' = b'
  (1 + hνw ≥ 1 is invertible), so a scheme run is determined by its data and its forces; with the force a function of
  the state (Nl), the whole trajectory is determined by the initial datum.

  Lean 4 core plus ns/EnstStep (StepC), ns/BaselQ (cancel), ns/DefectSplit (one_le pattern).
-/
import ns.EnstStep
import ns.BaselQ
import ns.TruncRate

namespace StepUnique
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem step_unique (h ν w a' b' a n : R) (hh : O.nn h) (hν : O.nn ν) (hw : O.nn w) (h10 : K.one ≠ K.zero)
    (ha : StepC K h ν w a' a n) (hb : StepC K h ν w b' a n) : a' = b' := by
  unfold StepC at ha hb
  have hx : O.nn (K.mul (K.mul h ν) w) := O.nn_mul _ _ (O.nn_mul _ _ hh hν) hw
  have hne : K.add K.one (K.mul (K.mul h ν) w) ≠ K.zero := by
    intro e
    have h1 : Le K O.toCone K.one (K.add K.one (K.mul (K.mul h ν) w)) := ⟨K.mul (K.mul h ν) w, hx, rfl⟩
    rw [e] at h1
    exact h10 (O.antisym _ _ h1 ⟨K.one, RatModel.nn_one' K O.toCone, by lib_ring⟩)
  exact BaselQ.cancel K O _ _ _ hne (ha.trans hb.symm)

end Gen

end StepUnique

#print axioms StepUnique.step_unique
