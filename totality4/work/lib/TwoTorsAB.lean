/-
  lib/TwoTorsAB.lean — T46 shared library, cycle 690 (G539, G540): action of the 2-torsion group on y² = x(x + α)(x + β).

  E : y² = x³ + (α+β)x² + αβ x (agent1 Z4Z2 has α = a², β = b²), T₀ = (0,0), T_α = (−α, 0), T_β = (−β, 0):
    tau0            τ₀(x, y) = (αβ w, −αβ y w²),  wx = 1
    tauA_on         w'(x + α) = 1 ⇒ τ_α(x, y) = (α(α−β)w' − α, −α(α−β) y w'²) ∈ E
    tauB_A_inv      inverse of x + α for τ_β P = (x + β) w r   (wx = 1, w_b(x + β) = 1, r(α − β) = 1)
    tauA_tauB       τ_α(τ_β P) = τ₀ P   (T_α + T_β = T₀)
  Lean 4 core only, no axioms.
-/
import lib.TwoTors

namespace LibTwoTorsAB
open DetChain LibRing LibChordA

variable {R : Type} (K : CRing R)

/-- On E ⇔ on the shifted curve (X = x + α). -/
theorem shift_on (α β x y : R) (h : onE K (K.add α β) (K.mul α β) K.zero x y) :
    onE K (sub K β (K.add α α)) (K.mul α (sub K α β)) K.zero (K.add x α) y := by
  unfold onE at *; rw [h]; lib_ring

theorem unshift_on (α β X y : R) (h : onE K (sub K β (K.add α α)) (K.mul α (sub K α β)) K.zero X y) :
    onE K (K.add α β) (K.mul α β) K.zero (sub K X α) y := by
  unfold onE at *; rw [h]; lib_ring

/-- **Adding T_α.** -/
theorem tauA_on (α β x y w' : R) (h : onE K (K.add α β) (K.mul α β) K.zero x y) (hw : K.mul w' (K.add x α) = K.one) :
    onE K (K.add α β) (K.mul α β) K.zero (sub K (K.mul (K.mul α (sub K α β)) w') α)
      (K.neg (K.mul (K.mul (K.mul α (sub K α β)) y) (K.mul w' w'))) :=
  unshift_on K α β _ _ (LibTwoTors.tauT_on K _ _ (K.add x α) y w' (shift_on K α β x y h) hw)

/-- Inverse of (x + α) for τ_β P. -/
theorem tauB_A_inv (α β x w wb r : R) (hw : K.mul w x = K.one) (hwb : K.mul wb (K.add x β) = K.one)
    (hr : K.mul r (sub K α β) = K.one) :
    K.mul (K.mul (K.mul (K.add x β) w) r) (K.add (sub K (K.mul (K.mul β (sub K β α)) wb) β) α) = K.one := by
  lib_lc K [hwb, hw, hr] [K.mul (K.mul (K.mul β (sub K β α)) w) r, K.mul (sub K α β) r, K.one]

/-- **τ_α ∘ τ_β = τ₀.** -/
theorem tauA_tauB (α β x y w wb r : R) (hw : K.mul w x = K.one) (hwb : K.mul wb (K.add x β) = K.one)
    (hr : K.mul r (sub K α β) = K.one) :
    sub K (K.mul (K.mul α (sub K α β)) (K.mul (K.mul (K.add x β) w) r)) α = K.mul (K.mul α β) w ∧
    K.neg (K.mul (K.mul (K.mul α (sub K α β)) (K.neg (K.mul (K.mul (K.mul β (sub K β α)) y) (K.mul wb wb))))
      (K.mul (K.mul (K.mul (K.add x β) w) r) (K.mul (K.mul (K.add x β) w) r)))
      = K.neg (K.mul (K.mul (K.mul α β) y) (K.mul w w)) := by
  refine ⟨?_, ?_⟩
  · lib_lc K [hr, hw] [K.mul (K.mul α (K.add x β)) w, α]
  · lib_lc K [hwb, hr]
      [K.neg (K.mul (K.mul (K.mul (K.mul (K.mul α β) y) (K.mul w w)) (K.mul (K.mul (sub K α β) r) (K.mul (sub K α β) r)))
          (K.add (K.mul wb (K.add x β)) K.one)),
       K.neg (K.mul (K.mul (K.mul (K.mul α β) y) (K.mul w w)) (K.add (K.mul (sub K α β) r) K.one))]

end LibTwoTorsAB

#print axioms LibTwoTorsAB.tauA_on
#print axioms LibTwoTorsAB.tauB_A_inv
#print axioms LibTwoTorsAB.tauA_tauB

#print axioms LibTwoTorsAB.shift_on
#print axioms LibTwoTorsAB.unshift_on
