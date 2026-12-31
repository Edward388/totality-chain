/-
  lang/FrobCountTr — LGL Shimura step E9 (genus 1, trace form of lang/FrobCountTri and lang/FrobCountFive). With the
  trace sequence s_n(a, q) and powers powR of lang/FrobTrace2, for Frobenius roots α, β (a = α + β, q = α β), Q = q^m
  and every m, the Lefschetz counts N_n = 1 + q^n − s_n(a, q) satisfy
      N_(3m) = N_m · (1 + Q^2 + s_m^2 − Q + s_m + Q s_m)                                            (count_tri_tr)
      N_(5m) = N_m · (s_m^4 + c s_m^3 + d s_m^2 + c d s_m + 5Q^2 + c^2 d),  c = Q + 1, d = c^2 − 5Q     (count_five_tr)
  through FrobWeil.s_weil and the bridge FrobCountDblTr.pw_powR.
    count_tri_tr, count_five_tr
  Lean 4 core plus lang/FrobCountTri, lang/FrobCountFive, lang/FrobCountDblTr; proofs by hand, no axioms.
-/
import lang.FrobCountTri
import lang.FrobCountFive
import lang.FrobCountDblTr

namespace FrobCountTr

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_(3m) = N_m · (cofactor) in trace form.** -/
theorem count_tri_tr (al be : R) (m : Nat) :
    K.add (K.add K.one (FrobTrace2.powR K (K.mul al be) (m + m + m))) (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) (m + m + m)))
    = K.mul (K.add (K.add K.one (FrobTrace2.powR K (K.mul al be) m)) (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))
        (K.add (K.add (K.add (K.add K.one (K.mul (FrobTrace2.powR K (K.mul al be) m) (FrobTrace2.powR K (K.mul al be) m))) (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m))) (K.neg (FrobTrace2.powR K (K.mul al be) m))) (K.add (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (K.mul (FrobTrace2.powR K (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))) := by
  rw [FrobWeil.s_weil K al be (m + m + m), FrobWeil.s_weil K al be m, ← FrobCountDblTr.pw_powR K al (m + m + m), ← FrobCountDblTr.pw_powR K be (m + m + m),
    ← FrobCountDblTr.pw_powR K al m, ← FrobCountDblTr.pw_powR K be m, ← FrobCountDblTr.pw_powR K (K.mul al be) (m + m + m),
    ← FrobCountDblTr.pw_powR K (K.mul al be) m]
  exact FrobCountTri.count_tri K al be (K.mul al be) m rfl

/-- **N_(5m) = N_m · (cofactor) in trace form.** -/
theorem count_five_tr (al be : R) (m : Nat) :
    K.add (K.add (FrobTrace2.powR K (K.mul al be) (m + m + m + m + m)) K.one) (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) (m + m + m + m + m)))
    = K.mul (K.add (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))
        (K.add (K.add (K.add (K.add (K.mul (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)) (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m))) (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))))
          (K.mul (K.add (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.add (FrobTrace2.powR K (K.mul al be) m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobTrace2.powR K (K.mul al be) m)))) (K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) m) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))) (K.mul (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.add (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.add (FrobTrace2.powR K (K.mul al be) m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobTrace2.powR K (K.mul al be) m))))) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))
          (K.add (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (FrobTrace2.powR K (K.mul al be) m) (FrobTrace2.powR K (K.mul al be) m))) (K.mul (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.add (FrobTrace2.powR K (K.mul al be) m) K.one)) (K.add (K.mul (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.add (FrobTrace2.powR K (K.mul al be) m) K.one)) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (FrobTrace2.powR K (K.mul al be) m))))))) := by
  rw [FrobWeil.s_weil K al be (m + m + m + m + m), FrobWeil.s_weil K al be m, ← FrobCountDblTr.pw_powR K al (m + m + m + m + m), ← FrobCountDblTr.pw_powR K be (m + m + m + m + m),
    ← FrobCountDblTr.pw_powR K al m, ← FrobCountDblTr.pw_powR K be m, ← FrobCountDblTr.pw_powR K (K.mul al be) (m + m + m + m + m),
    ← FrobCountDblTr.pw_powR K (K.mul al be) m]
  exact FrobCountFive.count_five K al be (K.mul al be) m rfl

end

end FrobCountTr

#print axioms FrobCountTr.count_tri_tr
#print axioms FrobCountTr.count_five_tr
