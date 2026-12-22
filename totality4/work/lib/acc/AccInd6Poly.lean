import lib.acc.AccSqExp
/-
  lib/acc/AccInd6Poly.lean — T46 shared library, P vs NP cell 5' (round 427, wall W60: an indicator bottom gate as a
  product of polynomials). For 0/1 inputs, [sum_j a_j x_j ≡ v mod 6] = ((1 + S + v) mod 2) * (P mod 3) with
  S = sum_j a_j x_j and P the explicit degree-2 polynomial of AccSqExp.ind3_sw (ind6_poly; cond_and splits the
  indicator of a conjunction). So every indicator bottom gate of the normal form of AccIndSplit is the product of a
  linear polynomial mod 2 and a degree-2 polynomial mod 3 of the inputs.
    cond_and, ind6_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccInd6Poly
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSqExp (pr)

theorem cond_and (b c : Bool) : cond (b && c) 1 0 = cond b 1 0 * cond c 1 0 := by
  cases b <;> cases c <;> rfl

/-- **Indicator mod 6 of a linear form = linear mod 2 times quadratic mod 3.** -/
theorem ind6_poly (a : Nat → Nat) (x : Nat → Bool) (n v : Nat) :
    cond (Nat.beq (md 6 (sw a x n)) (md 6 v)) 1 0
      = md 2 (1 + sw a x n + v)
        * md 3 (1 + 2 * (sw (fun j => a j * a j) x n + 2 * pr a x n + 2 * (2 * v) * sw a x n + 2 * v * (2 * v))) := by
  rw [LibAccCrt6.crt6, cond_and, LibAccCrt6.ind2, LibAccSqExp.ind3_sw]

end LibAccInd6Poly

#print axioms LibAccInd6Poly.cond_and
#print axioms LibAccInd6Poly.ind6_poly
