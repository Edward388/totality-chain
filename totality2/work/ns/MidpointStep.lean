/-
  ns/MidpointStep.lean — T37 cycle 212 (goal G1, step 3): Young's step for the Crank–Nicolson (midpoint) form.

  Lean 4 core plus lib/Gronwall (le, le_trans, le_mul_left), lib/RingTac. If
      Z′ ≤ Z + h(cXρσ − νσ²)   and   ρ² ≤ 2(Z + Z′)          (EnstrophyStep, Midpoint)
  then, with (2νσ − cXρ)² ≥ 0,
      2(2ν − hc²X²) Z′ ≤ 2(2ν + hc²X²) Z                                            (midpoint_step)
  i.e. Z′ ≤ Z (1 + a)/(1 − a), a = hc²X²/(2ν) < 1: the CN analogue of YoungStep (Z′ ≤ (1 + a) Z); the product
  over a run gives Π (1 + a_k)/(1 − a_k), bounded while Σ a_k stays small (Serrin, midpoint form).
-/
import lib.Gronwall

namespace MidpointStep
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

theorem midpoint_step (Z Z' h c X ρ σ ν : R) (hh : P.nn h) (hν : P.nn ν)
    (step : le K P Z' (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) ρ) σ) (K.mul ν (K.mul σ σ))))))
    (hρ : le K P (K.mul ρ ρ) (K.add (K.add Z Z) (K.add Z' Z'))) :
    le K P (K.add (K.mul (sub K (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z')
                  (K.mul (sub K (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z'))
      (K.add (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)
             (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)) := by
  have s1 := le_mul_left K P (P.nn_add _ _ (P.nn_add _ _ hν hν) (P.nn_add _ _ hν hν)) step
  have s2 := le_mul_left K P (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq X))) hρ
  unfold le at s1 s2 ⊢
  have g3 : P.nn (K.mul h (K.mul (sub K (K.mul (K.add ν ν) σ) (K.mul (K.mul c X) ρ))
      (sub K (K.mul (K.add ν ν) σ) (K.mul (K.mul c X) ρ)))) := P.nn_mul _ _ hh (P.nn_sq _)
  have e : sub K (K.add (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z)
             (K.mul (K.add (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z))
        (K.add (K.mul (sub K (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z')
               (K.mul (sub K (K.add ν ν) (K.mul h (K.mul (K.mul c c) (K.mul X X)))) Z'))
      = K.add (K.add
          (sub K (K.mul (K.add (K.add ν ν) (K.add ν ν))
            (K.add Z (K.mul h (sub K (K.mul (K.mul (K.mul c X) ρ) σ) (K.mul ν (K.mul σ σ))))))
            (K.mul (K.add (K.add ν ν) (K.add ν ν)) Z'))
          (sub K (K.mul (K.mul h (K.mul (K.mul c c) (K.mul X X))) (K.add (K.add Z Z) (K.add Z' Z')))
            (K.mul (K.mul h (K.mul (K.mul c c) (K.mul X X))) (K.mul ρ ρ))))
          (K.mul h (K.mul (sub K (K.mul (K.add ν ν) σ) (K.mul (K.mul c X) ρ))
            (sub K (K.mul (K.add ν ν) σ) (K.mul (K.mul c X) ρ)))) := by lib_ring
  rw [e]; exact P.nn_add _ _ (P.nn_add _ _ s1 s2) g3

end MidpointStep

#print axioms MidpointStep.midpoint_step
