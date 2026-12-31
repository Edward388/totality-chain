/-
  lang/FrobCountTri — LGL Shimura step E9 (genus 1: the count over F_(q^(3m)) for every m). For the Frobenius roots
  α, β of an elliptic curve over F_q (α β = q), s_m = α^m + β^m and Q = q^m:
      α^(3m) + β^(3m) = s_m^3 − 3 Q s_m                                                             (ps_tri)
      N_(3m) = 1 + Q^3 − (α^(3m) + β^(3m)) = (1 + Q − s_m)(1 + Q^2 + s_m^2 − Q + s_m + Q s_m)       (count_tri)
  so N_m divides N_(3m) with an explicit cofactor (the identity a^3 + b^3 + c^3 − 3abc with a = 1, b = Q, c = −s_m);
  the general form of lang/FrobCount3 (m = 1). Powers are lang/FrobCountDbl.pw.
    ps_tri, count_tri
  Lean 4 core plus lang/FrobCountDbl; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobCountDbl

namespace FrobCountTri

open DetChain LibRing FrobCountDbl

section
variable {R : Type} (K : CRing R)

/-- **α^(3m) + β^(3m) = s_m^3 − 3 q^m s_m.** -/
theorem ps_tri (al be q : R) (m : Nat) (hq : K.mul al be = q) :
    K.add (FrobCountDbl.pw K al (m + m + m)) (FrobCountDbl.pw K be (m + m + m))
    = K.add (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (FrobCountDbl.pw K q m) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))) := by
  rw [FrobCountDbl.pw_add K al (m + m) m, FrobCountDbl.pw_add K al m m, FrobCountDbl.pw_add K be (m + m) m, FrobCountDbl.pw_add K be m m, ← hq, ← FrobCountDbl.pw_mul K al be m]
  lib_ring

/-- **N_(3m) = N_m · (1 + Q^2 + s_m^2 − Q + s_m + Q s_m).** -/
theorem count_tri (al be q : R) (m : Nat) (hq : K.mul al be = q) :
    K.add (K.add K.one (FrobCountDbl.pw K q (m + m + m))) (K.neg (K.add (FrobCountDbl.pw K al (m + m + m)) (FrobCountDbl.pw K be (m + m + m))))
    = K.mul (K.add (K.add K.one (FrobCountDbl.pw K q m)) (K.neg (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))
        (K.add (K.add (K.add (K.add K.one (K.mul (FrobCountDbl.pw K q m) (FrobCountDbl.pw K q m))) (K.mul (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)))) (K.neg (FrobCountDbl.pw K q m))) (K.add (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m)) (K.mul (FrobCountDbl.pw K q m) (K.add (FrobCountDbl.pw K al m) (FrobCountDbl.pw K be m))))) := by
  rw [FrobCountDbl.pw_add K q (m + m) m, FrobCountDbl.pw_add K q m m, FrobCountDbl.pw_add K al (m + m) m, FrobCountDbl.pw_add K al m m, FrobCountDbl.pw_add K be (m + m) m,
    FrobCountDbl.pw_add K be m m, ← hq, ← FrobCountDbl.pw_mul K al be m]
  lib_ring

end

end FrobCountTri

#print axioms FrobCountTri.ps_tri
#print axioms FrobCountTri.count_tri
