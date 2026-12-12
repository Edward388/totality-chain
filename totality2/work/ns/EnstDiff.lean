/-
  ns/EnstDiff.lean — T37 cycle 1029 (goal G671, piece a): the implicit-viscosity step is linear, so the difference of
  two solutions obeys the same step with the force difference:
    step_sub   Step(a', a, N_a), Step(b', b, N_b)  ⇒  Step(a' − b', a − b, N_a − N_b)
  (componentwise (1 + hνw)(a' − b') = (a − b) + h(N_a − N_b)). Then EnstStep.enst_step bounds the enstrophy of the
  difference by the force difference, which ForceBilin.Nl_diff splits as N(δ, a) + N(b, δ).

  Lean 4 core plus ns/EnstStep, ns/FourierGalerkin (add3, neg3).
-/
import ns.EnstStep

namespace EnstDiff
open DetChain NSChain LibRing FourierGalerkin EnstStep

section Gen
variable {R : Type} (K : CRing R)

def sub3 (X Y : V3 R) : V3 R := add3 K X (neg3 K Y)

theorem stepc_sub (h ν w a' a n b' b m : R) (ha : StepC K h ν w a' a n) (hb : StepC K h ν w b' b m) :
    StepC K h ν w (K.add a' (K.neg b')) (K.add a (K.neg b)) (K.add n (K.neg m)) := by
  unfold StepC at *
  have e : K.mul (K.add K.one (K.mul (K.mul h ν) w)) (K.add a' (K.neg b'))
      = K.add (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a') (K.neg (K.mul (K.add K.one (K.mul (K.mul h ν) w)) b')) := by
    lib_ring
  rw [e, ha, hb]; lib_ring

theorem step_sub (h ν w : R) (a' a Na b' b Nb : V3 R) (ha : Step K h ν w a' a Na) (hb : Step K h ν w b' b Nb) :
    Step K h ν w (sub3 K a' b') (sub3 K a b) (sub3 K Na Nb) :=
  ⟨stepc_sub K h ν w _ _ _ _ _ _ ha.1 hb.1, stepc_sub K h ν w _ _ _ _ _ _ ha.2.1 hb.2.1,
   stepc_sub K h ν w _ _ _ _ _ _ ha.2.2 hb.2.2⟩

end Gen

end EnstDiff

#print axioms EnstDiff.stepc_sub
#print axioms EnstDiff.step_sub
