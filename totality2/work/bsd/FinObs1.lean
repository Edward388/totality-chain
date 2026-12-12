/-
  bsd/FinObs1.lean — T39 (goal G289f-4h-6, tool): bsd/FinObs.fin_gen for a class (d₁, d) with any first coordinate:
  for integers with
      X = d₁U²,  X − NT² = d·V²,  Y² = X(X − NT²)(X + NT²),  u·X + v·T = 1,  X ≠ 0,  X − NT² ≠ 0,
  a local obstruction (every W with d₁U² − NT² = dV², d₁²d·U² + d₁dN·T² = W² forces p ∣ U and p ∣ T, p ≥ 2)
  gives a contradiction.
    p_ndvd_one1, fin_gen1
  Lean 4 core plus bsd/FinObs.
-/
import bsd.FinObs

namespace FinObs1
open LibGcd LibInt SqRes Assemble3 FinObs

theorem p_ndvd_one1 (p : Nat) (hp : 2 ≤ p) (d1 X T u v U : Int) (hX : X = d1 * (U * U)) (huv : u * X + v * T = 1)
    (h : IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T) : False := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have e : (1 : Int) = Int.ofNat p * (u * d1 * a * U + v * b) :=
    calc (1 : Int) = u * X + v * T := huv.symm
      _ = u * (d1 * (U * U)) + v * (Int.ofNat p * b) := by rw [hX, hb]
      _ = u * (d1 * ((Int.ofNat p * a) * U)) + v * (Int.ofNat p * b) := by
          rw [show U * U = (Int.ofNat p * a) * U from congrArg (· * U) ha]
      _ = Int.ofNat p * (u * d1 * a * U + v * b) := by lib_int
  exact two_le_ne p hp _ e

/-- **A local obstruction at some prime excludes the class (d₁, d).** -/
theorem fin_gen1 (N : Nat) (d1 d X T Y u v U V : Int) (hX : X = d1 * (U * U))
    (hXm : X - Int.ofNat N * (T * T) = d * (V * V))
    (hY : Y * Y = X * ((X - Int.ofNat N * (T * T)) * (X + Int.ofNat N * (T * T)))) (huv : u * X + v * T = 1)
    (h0 : X ≠ 0) (h1 : X - Int.ofNat N * (T * T) ≠ 0)
    (hobs : ∀ W : Int, d1 * (U * U) - Int.ofNat N * (T * T) = d * (V * V) →
      (d1 * d1 * d) * (U * U) + (d1 * d * Int.ofNat N) * (T * T) = W * W →
      ∃ p : Nat, 2 ≤ p ∧ IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T) : False := by
  have hU : U ≠ 0 := fun h => h0 (by rw [hX, h] <;> lib_int)
  have hV : V ≠ 0 := fun h => h1 (by rw [hXm, h] <;> lib_int)
  have e : Y * Y = (U * V) * (U * V) * ((d1 * d1 * d) * (U * U) + (d1 * d * Int.ofNat N) * (T * T)) := by
    rw [hY, hXm, hX]; lib_int
  obtain ⟨W, _, hW⟩ := isq_dvd (U * V) Y _ (SqClass.mul_ne_zero' hU hV) e
  have e1 : d1 * (U * U) - Int.ofNat N * (T * T) = d * (V * V) := by rw [← hX]; exact hXm
  obtain ⟨p, hp, hd⟩ := hobs W e1 hW.symm
  exact p_ndvd_one1 p hp d1 X T u v U hX huv hd

end FinObs1

#print axioms FinObs1.p_ndvd_one1
#print axioms FinObs1.fin_gen1
