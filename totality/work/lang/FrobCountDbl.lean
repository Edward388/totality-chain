/-
  lang/FrobCountDbl — LGL Shimura step E9 (genus 1: the count over F_(q^(2m)) for every m). For the Frobenius roots
  α, β of an elliptic curve over F_q (α β = q) and s_m = α^m + β^m:
      α^(2m) + β^(2m) = s_m^2 − 2 q^m                                                               (ps_dbl)
      N_(2m) = q^(2m) + 1 − (α^(2m) + β^(2m)) = (q^m + 1 − s_m)(q^m + 1 + s_m) = N_m · N_m'           (count_dbl)
  where N_m' is the count of the quadratic twist over F_(q^m). This is the general form of lang/FrobCount4 (m = 2)
  and lang/FrobCount6 (m = 3). Powers are the structural recursion pw (pw_add, pw_mul).
    pw_add, pw_mul, ps_dbl, count_dbl
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace FrobCountDbl

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- x^n by structural recursion. -/
def pw (x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul x (pw x n)

/-- **x^(m+n) = x^m x^n.** -/
theorem pw_add (x : R) (m : Nat) : ∀ n, pw K x (m + n) = K.mul (pw K x m) (pw K x n)
  | 0 => by
    show pw K x m = K.mul (pw K x m) K.one
    lib_ring
  | n + 1 => by
    show K.mul x (pw K x (m + n)) = K.mul (pw K x m) (K.mul x (pw K x n))
    rw [pw_add x m n]
    lib_ring

/-- **x^n y^n = (x y)^n.** -/
theorem pw_mul (x y : R) : ∀ n, K.mul (pw K x n) (pw K y n) = pw K (K.mul x y) n
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul x (pw K x n)) (K.mul y (pw K y n)) = K.mul (K.mul x y) (pw K (K.mul x y) n)
    rw [← pw_mul x y n]
    lib_ring

/-- **α^(2m) + β^(2m) = s_m^2 − 2 q^m.** -/
theorem ps_dbl (al be q : R) (m : Nat) (hq : K.mul al be = q) :
    K.add (pw K al (m + m)) (pw K be (m + m))
    = K.add (K.mul (K.add (pw K al m) (pw K be m)) (K.add (pw K al m) (pw K be m))) (K.neg (K.add (pw K q m) (pw K q m))) := by
  rw [pw_add K al m m, pw_add K be m m, ← hq, ← pw_mul K al be m]
  lib_ring

/-- **N_(2m) = (q^m + 1 − s_m)(q^m + 1 + s_m).** -/
theorem count_dbl (al be q : R) (m : Nat) (hq : K.mul al be = q) :
    K.add (K.add (pw K q (m + m)) K.one) (K.neg (K.add (pw K al (m + m)) (pw K be (m + m))))
    = K.mul (K.add (K.add (pw K q m) K.one) (K.neg (K.add (pw K al m) (pw K be m))))
        (K.add (K.add (pw K q m) K.one) (K.add (pw K al m) (pw K be m))) := by
  rw [pw_add K q m m, pw_add K al m m, pw_add K be m m, ← hq, ← pw_mul K al be m]
  lib_ring

end

end FrobCountDbl

#print axioms FrobCountDbl.pw_add
#print axioms FrobCountDbl.pw_mul
#print axioms FrobCountDbl.ps_dbl
#print axioms FrobCountDbl.count_dbl
