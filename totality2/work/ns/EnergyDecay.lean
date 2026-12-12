/-
  ns/EnergyDecay.lean — T37 cycle 170: exponential energy decay of every discrete run on T³ (mean zero).

  Lean 4 core plus lib/Gronwall (le, gronwall_hom, pw), lib/RingTac. If each step satisfies the discrete Leray
  inequality E_{k+1} + hν Z_k ≤ E_k and the Poincaré inequality E_k ≤ Z_k (all modes |k| ≥ 1; BiotSavart.
  poincare_mode per mode), and hν ≤ 1, then
      E_N ≤ (1 − hν)^N E_0 .
  The energy of every run decays at the viscous rate, whatever the nonlinearity does (it is energy-neutral):
  only the enstrophy can grow, which is where the regularity question sits.
-/
import lib.Gronwall

namespace EnergyDecay
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

theorem decay_step (E E' Z hν : R) (hh : P.nn hν) (hstep : le K P (K.add E' (K.mul hν Z)) E)
    (hp : le K P E Z) : le K P E' (K.mul (sub K K.one hν) E) := by
  unfold le at hstep hp ⊢
  rw [show sub K (K.mul (sub K K.one hν) E) E'
      = K.add (sub K E (K.add E' (K.mul hν Z))) (K.mul hν (sub K Z E)) by lib_ring]
  exact P.nn_add _ _ hstep (P.nn_mul _ _ hh hp)

/-- **Exponential energy decay.** -/
theorem decay (E Z : Nat → R) (hν : R) (hh : P.nn hν) (h1 : P.nn (sub K K.one hν))
    (hstep : ∀ k, le K P (K.add (E (k + 1)) (K.mul hν (Z k))) (E k)) (hp : ∀ k, le K P (E k) (Z k)) (N : Nat) :
    le K P (E N) (K.mul (pw K (sub K K.one hν) N) (E 0)) :=
  gronwall_hom K P E (sub K K.one hν) h1 (fun k => decay_step K P _ _ _ hν hh (hstep k) (hp k)) N

end EnergyDecay

#print axioms EnergyDecay.decay_step
#print axioms EnergyDecay.decay
