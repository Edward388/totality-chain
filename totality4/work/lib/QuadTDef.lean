/-
  lib/QuadTDef.lean — T46 shared library (G2168): the norm a² + tab + nb² of ℤ[θ]/(θ² − tθ + n) (lib/QuadT.nT over
  ℤ) is positive definite when 4n − t² > 0.
    four_nT             4(a² + tab + nb²) = (2a + tb)² + (4n − t²) b²
    sq_zero             B·B = 0 ⇒ B = 0 (Nat)
    nat_lin_zero        P + (k + 1)·Q = 0 ⇒ P = 0 ∧ Q = 0 (Nat)
    nT_zero             4n − t² = k + 1, a² + tab + nb² = 0 ⇒ a = 0 ∧ b = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11Units

namespace LibQuadTDef
open LibQuat11Units

theorem four_nT (t n a b : Int) :
    4 * (a * a + t * (a * b) + n * (b * b)) = (2 * a + t * b) * (2 * a + t * b) + (4 * n - t * t) * (b * b) := by
  lib_int

theorem sq_zero : ∀ {B : Nat}, B * B = 0 → B = 0
  | 0, _ => rfl
  | k + 1, h => Nat.noConfusion (show Nat.succ ((k + 1) * k + k) = 0 from h)

theorem nat_lin_zero {P Q k : Nat} (h : P + (k + 1) * Q = 0) : P = 0 ∧ Q = 0 := by
  cases Q with
  | zero => exact ⟨h, rfl⟩
  | succ q => exact Nat.noConfusion (show Nat.succ (P + ((k + 1) * q + k)) = 0 from h)

/-- **Positive definiteness of the norm form.** -/
theorem nT_zero {t n a b : Int} {k : Nat} (hD : 4 * n - t * t = Int.ofNat (k + 1))
    (h : a * a + t * (a * b) + n * (b * b) = 0) : a = 0 ∧ b = 0 := by
  have h4 := four_nT t n a b
  rw [h, hD, sqc (2 * a + t * b), sqc b] at h4
  have hN := nat_lin_zero (P := (2 * a + t * b).natAbs * (2 * a + t * b).natAbs) (Q := b.natAbs * b.natAbs) (k := k)
    (ofNat_inj h4.symm)
  have b0 := abs_zero (sq_zero hN.2)
  refine ⟨?_, b0⟩
  rw [b0] at hN
  have h2 := abs_zero (sq_zero hN.1)
  rw [show 2 * a + t * 0 = 2 * a by lib_int] at h2
  -- 2a = 0 ⇒ a = 0
  cases a with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m => exact Int.noConfusion h2 (fun h => Nat.noConfusion (show Nat.succ (2 * m + 1) = 0 from h))
  | negSucc m => exact Int.noConfusion h2

end LibQuadTDef

#print axioms LibQuadTDef.four_nT
#print axioms LibQuadTDef.sq_zero
#print axioms LibQuadTDef.nat_lin_zero
#print axioms LibQuadTDef.nT_zero
