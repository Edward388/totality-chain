/-
  lang/FrobCountFive — LGL Shimura step E9 (genus 1: the count over F_(q^(5m)) for every m). For the Frobenius roots
  α, β of an elliptic curve over F_q (α β = q), s = α^m + β^m, Q = q^m, c = Q + 1 and d = c^2 − 5Q:
      N_(5m) = Q^5 + 1 − (α^(5m) + β^(5m)) = N_m (s^4 + c s^3 + d s^2 + c d s + 5Q^2 + c^2 d),   N_m = c − s   (count_five)
  the cofactor of lang/FrobCount5 (m = 1) with q, a replaced by q^m, s_m. Powers are lang/FrobCountDbl.pw.
    count_five
  Lean 4 core plus lang/FrobCountDbl; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobCountDbl

namespace FrobCountFive

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_(5m) = N_m · (s^4 + c s^3 + d s^2 + c d s + 5Q^2 + c^2 d).** -/
theorem count_five (al be q : R) (m : Nat) (hq : K.mul al be = q) :
    K.add (K.add (FrobCountDbl.pw K q (m + m + m + m + m)) K.one) (K.neg (K.add (FrobCountDbl.pw K al (m + m + m + m + m)) (FrobCountDbl.pw K be (m + m + m + m + m))))
    = K.mul (K.add (K.add (FrobCountDbl.pw K q m) K.one) (K.neg (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))
        (K.add (K.add (K.add (K.add (K.mul (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)))) (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))))
          (K.mul (K.add (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.add (FrobCountDbl.pw K q m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobCountDbl.pw K q m)))) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))) (K.mul (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.add (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.add (FrobCountDbl.pw K q m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobCountDbl.pw K q m))))) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))
          (K.add (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (FrobCountDbl.pw K q m) (FrobCountDbl.pw K q m))) (K.mul (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.add (FrobCountDbl.pw K q m) K.one)) (K.add (K.mul (K.add (FrobCountDbl.pw K q m) K.one) (K.add (FrobCountDbl.pw K q m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobCountDbl.pw K q m))))))) := by
  rw [FrobCountDbl.pw_add K q (m + m + m + m) m, FrobCountDbl.pw_add K q (m + m + m) m, FrobCountDbl.pw_add K q (m + m) m, FrobCountDbl.pw_add K q m m,
    FrobCountDbl.pw_add K al (m + m + m + m) m, FrobCountDbl.pw_add K al (m + m + m) m, FrobCountDbl.pw_add K al (m + m) m, FrobCountDbl.pw_add K al m m,
    FrobCountDbl.pw_add K be (m + m + m + m) m, FrobCountDbl.pw_add K be (m + m + m) m, FrobCountDbl.pw_add K be (m + m) m, FrobCountDbl.pw_add K be m m, ← hq, ← FrobCountDbl.pw_mul K al be m]
  lib_ring

end

end FrobCountFive

#print axioms FrobCountFive.count_five
