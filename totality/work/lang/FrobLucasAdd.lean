/-
  lang/FrobLucasAdd — LGL Shimura step E9 (genus 1: the addition law of the power sums). For the Frobenius roots
  α, β of an elliptic curve over F_q (α β = q) and s_j = α^j + β^j:
      s_(k+2n) + q^n s_k = s_(k+n) s_n                                                             (lucas_add)
  so the traces over all extensions F_(q^j) follow from s_k, s_n, s_(k+n) without the order-2 recursion; with k = 0
  (s_0 = 2) it gives s_(2n) = s_n^2 − 2 q^n again (lang/FrobCountDbl.ps_dbl). Powers are lang/FrobCountDbl.pw.
    lucas_add
  Lean 4 core plus lang/FrobCountDbl; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobCountDbl

namespace FrobLucasAdd

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **s_(k+2n) + q^n s_k = s_(k+n) s_n.** -/
theorem lucas_add (al be q : R) (k n : Nat) (hq : K.mul al be = q) :
    K.add (K.add (FrobCountDbl.pw K al (k + n + n)) (FrobCountDbl.pw K be (k + n + n))) (K.mul (FrobCountDbl.pw K q n) (K.add (FrobCountDbl.pw K al k) (FrobCountDbl.pw K be k))) = K.mul (K.add (FrobCountDbl.pw K al (k + n)) (FrobCountDbl.pw K be (k + n))) (K.add (FrobCountDbl.pw K al n) (FrobCountDbl.pw K be n)) := by
  rw [FrobCountDbl.pw_add K al (k + n) n, FrobCountDbl.pw_add K al k n, FrobCountDbl.pw_add K be (k + n) n,
    FrobCountDbl.pw_add K be k n, ← hq, ← FrobCountDbl.pw_mul K al be n]
  lib_ring

end

end FrobLucasAdd

#print axioms FrobLucasAdd.lucas_add
