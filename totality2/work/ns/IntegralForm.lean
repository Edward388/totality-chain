/-
  ns/IntegralForm.lean — T37 cycle 1177 (goal G764a): the integrated form of the implicit-viscosity scheme, over any
  commutative ring. From StepC: (1 + hνw)a' = a + hN, i.e. a' − a = h(N − νw·a'):
    step_diff    a_{k+1} − a_k = h·(N_k − νw·a_{k+1})
    integral     a_n − a_0 = Σ_{k<n} h·(N_k − νw·a_{k+1})            (discrete Duhamel / weak form)
  So along the step-halving sequence the coefficients satisfy the time-integrated Galerkin equation with Riemann sums
  of the force and the dissipation; with the Cauchy modulus of DyadicCoef this is the discrete form of
  a(t) − a(0) = ∫₀ᵗ (N(a) − νw a) ds for the limit.

  Lean 4 core plus NSChain (sumN), ns/EnstStep (StepC), ns/TimeLipN (tele_fwd), lib/RingTac.
-/
import ns.TimeLipN
import ns.AbelCount

namespace IntegralForm
open DetChain NSChain LibRing EnstStep TimeLipN

section Gen
variable {R : Type} (K : CRing R)

theorem step_diff (h ν w a' a n : R) (hs : StepC K h ν w a' a n) :
    K.add a' (K.neg a) = K.mul h (K.add n (K.neg (K.mul (K.mul ν w) a'))) := by
  unfold StepC at hs
  calc K.add a' (K.neg a) = K.add (K.add (K.mul (K.add K.one (K.mul (K.mul h ν) w)) a') (K.neg a))
        (K.neg (K.mul (K.mul (K.mul h ν) w) a')) := by lib_ring
    _ = K.add (K.add (K.add a (K.mul h n)) (K.neg a)) (K.neg (K.mul (K.mul (K.mul h ν) w) a')) := by rw [hs]
    _ = _ := by lib_ring

theorem integral (h ν w : R) (a N : Nat → R) (hs : ∀ k, StepC K h ν w (a (k + 1)) (a k) (N k)) (n : Nat) :
    K.add (a n) (K.neg (a 0)) = sumN K (fun k => K.mul h (K.add (N k) (K.neg (K.mul (K.mul ν w) (a (k + 1)))))) n := by
  rw [← tele_fwd K a n]
  exact AbelCount.sumN_congr K _ _ (fun k => step_diff K h ν w (a (k + 1)) (a k) (N k) (hs k)) n

end Gen

end IntegralForm

#print axioms IntegralForm.step_diff
#print axioms IntegralForm.integral
