/-
  lang/FrobLucasTr — LGL Shimura step E9 (genus 1, trace form of lang/FrobLucasAdd). With the trace sequence s_n(a, q)
  and powers powR of lang/FrobTrace2, for Frobenius roots α, β (a = α + β, q = α β) and all k, n:
      s_(k+2n)(a, q) + q^n s_k(a, q) = s_(k+n)(a, q) s_n(a, q)                                     (lucas_add_tr)
  the addition law of the Lefschetz traces tr(Frob^j), through FrobWeil.s_weil and FrobCountDblTr.pw_powR.
    lucas_add_tr
  Lean 4 core plus lang/FrobLucasAdd, lang/FrobCountDblTr; proofs by hand, no axioms.
-/
import lang.FrobLucasAdd
import lang.FrobCountDblTr

namespace FrobLucasTr

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **s_(k+2n) + q^n s_k = s_(k+n) s_n for the Lefschetz traces.** -/
theorem lucas_add_tr (al be : R) (k n : Nat) :
    K.add (FrobTrace2.sN K (K.add al be) (K.mul al be) (k + n + n)) (K.mul (FrobTrace2.powR K (K.mul al be) n) (FrobTrace2.sN K (K.add al be) (K.mul al be) k)) = K.mul (FrobTrace2.sN K (K.add al be) (K.mul al be) (k + n)) (FrobTrace2.sN K (K.add al be) (K.mul al be) n) := by
  rw [FrobWeil.s_weil K al be (k + n + n), FrobWeil.s_weil K al be k, FrobWeil.s_weil K al be (k + n),
    FrobWeil.s_weil K al be n, ← FrobCountDblTr.pw_powR K al (k + n + n), ← FrobCountDblTr.pw_powR K be (k + n + n),
    ← FrobCountDblTr.pw_powR K al k, ← FrobCountDblTr.pw_powR K be k, ← FrobCountDblTr.pw_powR K al (k + n),
    ← FrobCountDblTr.pw_powR K be (k + n), ← FrobCountDblTr.pw_powR K al n, ← FrobCountDblTr.pw_powR K be n,
    ← FrobCountDblTr.pw_powR K (K.mul al be) n]
  exact FrobLucasAdd.lucas_add K al be (K.mul al be) k n rfl

end

end FrobLucasTr

#print axioms FrobLucasTr.lucas_add_tr
