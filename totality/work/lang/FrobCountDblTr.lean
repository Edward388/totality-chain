/-
  lang/FrobCountDblTr — LGL Shimura step E9 (genus 1, trace form of lang/FrobCountDbl). With the trace sequence
  s_n(a, q) and powers powR of lang/FrobTrace2 (the Lefschetz traces tr(Frob^n) of lang/FrobWeil), for Frobenius roots
  α, β (a = α + β, q = α β) and every m:
      1 + q^(2m) − s_(2m)(a, q) = (q^m + 1 − s_m(a, q)) (q^m + 1 + s_m(a, q))                        (count_dbl_tr)
  i.e. N_(2m) = N_m · N_m' for the Lefschetz counts N_n = 1 + q^n − tr(Frob^n). The bridge pw = powR (pw_powR)
  identifies the power functions of lang/FrobCountDbl and lang/FrobTrace2.
    pw_powR, count_dbl_tr
  Lean 4 core plus lang/FrobCountDbl, lang/FrobWeil; proofs by hand, no axioms.
-/
import lang.FrobCountDbl
import lang.FrobWeil

namespace FrobCountDblTr

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **The two power functions agree.** -/
theorem pw_powR (x : R) : ∀ n, FrobCountDbl.pw K x n = FrobTrace2.powR K x n
  | 0 => rfl
  | n + 1 => by
    show K.mul x (FrobCountDbl.pw K x n) = K.mul x (FrobTrace2.powR K x n)
    rw [pw_powR x n]

/-- **N_(2m) = N_m · N_m' in trace form.** -/
theorem count_dbl_tr (al be : R) (m : Nat) :
    K.add (K.add (FrobTrace2.powR K (K.mul al be) (m + m)) K.one)
        (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) (m + m)))
    = K.mul (K.add (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (K.neg (FrobTrace2.sN K (K.add al be) (K.mul al be) m)))
        (K.add (K.add (FrobTrace2.powR K (K.mul al be) m) K.one) (FrobTrace2.sN K (K.add al be) (K.mul al be) m)) := by
  rw [FrobWeil.s_weil K al be (m + m), FrobWeil.s_weil K al be m, ← pw_powR K al (m + m), ← pw_powR K be (m + m),
    ← pw_powR K al m, ← pw_powR K be m, ← pw_powR K (K.mul al be) (m + m), ← pw_powR K (K.mul al be) m]
  exact FrobCountDbl.count_dbl K al be (K.mul al be) m rfl

end

end FrobCountDblTr

#print axioms FrobCountDblTr.pw_powR
#print axioms FrobCountDblTr.count_dbl_tr
