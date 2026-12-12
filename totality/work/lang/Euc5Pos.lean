/-
  lang/Euc5Pos — T49 (general α at ℓ = 5, step 11): **the norm form of ℤ[ζ_5] is nonnegative**: an integer
  sum-of-squares certificate 16·N5 = Q1² + 5(Q2² + Q3² + Q4²) (from A = x·x̄ over ℚ(√5), its LDL form, and Galois
  pairing of the products; data/t49/euc5_sos.py), hence N5(x) is a natural number.
    Q1 Q2 Q3 Q4, sos, nonneg16, n5_nat
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.Euc5Form
import lang.Euc5Ord

namespace Euc5Pos

open Euc5Form

def Q1 (a b c d : Int) : Int := (4) * a * a + (-2) * a * b + (-2) * a * c + (-2) * a * d + (-1) * b * b + (3) * b * c + (3) * b * d + (-1) * c * c + (-2) * c * d + (-1) * d * d

def Q2 (a b c d : Int) : Int := (2) * a * b + (-1) * b * b + (-1) * b * c + (1) * b * d + (1) * c * c + (-1) * d * d

def Q3 (a b c d : Int) : Int := (-2) * a * c + (2) * a * d + (1) * b * b + (-1) * b * c + (-1) * b * d + (1) * c * c + (-1) * d * d

def Q4 (_a b c d : Int) : Int := (1) * b * b + (-1) * b * c + (1) * b * d + (-1) * c * c + (2) * c * d + (-1) * d * d

theorem sos (a b c d : Int) :
    16 * N5 a b c d = Q1 a b c d * Q1 a b c d + 5 * (Q2 a b c d * Q2 a b c d + Q3 a b c d * Q3 a b c d + Q4 a b c d * Q4 a b c d) := by
  unfold N5 Q1 Q2 Q3 Q4
  lib_int

theorem nonneg16 (N : Int) (S : Nat) (h : 16 * N = Int.ofNat S) : ∃ m : Nat, N = Int.ofNat m := by
  cases N with
  | ofNat m => exact ⟨m, rfl⟩
  | negSucc k => exact Int.noConfusion (show Int.ofNat S = Int.negSucc (16 * k + 15) from h.symm)

/-- **N5 takes natural values.** -/
theorem n5_nat (a b c d : Int) : ∃ m : Nat, N5 a b c d = Int.ofNat m :=
  match Euc5Ord.sq_nat (Q1 a b c d), Euc5Ord.sq_nat (Q2 a b c d), Euc5Ord.sq_nat (Q3 a b c d), Euc5Ord.sq_nat (Q4 a b c d) with
  | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩ =>
    nonneg16 _ (m1 * m1 + 5 * (m2 * m2 + m3 * m3 + m4 * m4)) (by
      rw [sos, h1, h2, h3, h4]
      rfl)

end Euc5Pos

#print axioms Euc5Pos.Q1
#print axioms Euc5Pos.Q2
#print axioms Euc5Pos.Q3
#print axioms Euc5Pos.Q4
#print axioms Euc5Pos.sos
#print axioms Euc5Pos.nonneg16
#print axioms Euc5Pos.n5_nat
