/-
  lib/CycChar.lean — T46 shared library, cycle 357 (G35): characters of ℤ/N and the two orthogonality relations.

  Integral domain L, ζ of order N, ζ ζ' = 1;  χ_a(x) = (ζ^a)^x,  χ̄_a(x) = (ζ'^a)^x:
    chi_add       χ_a(x + y) = χ_a(x) χ_a(y)
    chi_mul_idx   χ_a(x) χ_b(x) = χ_{a+b}(x)
    row_orth      a, b < N:  Σ_{x<N} χ_a(x) χ̄_b(x) = N [a = b]
    col_orth      x, y < N:  Σ_{a<N} χ_a(x) χ̄_a(y) = N [x = y]
  (character form of FinFourier.orth.)
  Lean 4 core only, no axioms.
-/
import lib.PermMul

namespace LibCycChar
open DetChain LibRing LibSum LibSemi LibLegSum LibOrd LibFinFourier

variable {L : Type} (K : CRing L)

def chi (ζ : L) (a x : Nat) : L := pw K (pw K ζ a) x

theorem chi_add (ζ : L) (a x y : Nat) : chi K ζ a (x + y) = K.mul (chi K ζ a x) (chi K ζ a y) := pw_add_r K _ x y

theorem chi_mul_idx (ζ : L) (a b x : Nat) : K.mul (chi K ζ a x) (chi K ζ b x) = chi K ζ (a + b) x := by
  unfold chi; rw [← LibCentralBinom2.pw_mul, ← pw_add_r]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **Row orthogonality.** -/
theorem row_orth {a b : Nat} (ha : a < N) (hb : b < N) :
    sum (toSemi K) (fun x => K.mul (chi K ζ a x) (chi K ζ' b x)) (rng N) = K.mul (indK (toSemi K) (decide (a = b))) (castN K N) := by
  rw [← orth K hK h10 hz hzz ha hb]
  apply sum_ext (toSemi K); intro x
  unfold chi; rw [LibCentralBinom2.pw_mul]

include hK h10 hz hzz in
/-- **Column orthogonality.** -/
theorem col_orth {x y : Nat} (hx : x < N) (hy : y < N) :
    sum (toSemi K) (fun a => K.mul (chi K ζ a x) (chi K ζ' a y)) (rng N) = K.mul (indK (toSemi K) (decide (x = y))) (castN K N) := by
  rw [← orth K hK h10 hz hzz hx hy]
  apply sum_ext (toSemi K); intro a
  unfold chi; rw [LibCharFF.pw_swap K ζ a x, LibCharFF.pw_swap K ζ' a y, LibCentralBinom2.pw_mul]

end LibCycChar

#print axioms LibCycChar.chi_add
#print axioms LibCycChar.chi_mul_idx
#print axioms LibCycChar.row_orth
#print axioms LibCycChar.col_orth
