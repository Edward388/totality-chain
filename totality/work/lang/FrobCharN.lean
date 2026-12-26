/-
  lang/FrobCharN — LGL Shimura step, piece E9 (the characteristic polynomial of Frobenius over every extension). For
  the Frobenius matrix F on H^1 of a genus one curve with tr F = a and det F = q (lang/WeilPairDet.det_of_pair), the
  power F^n (the Frobenius of F_(q^n)) has trace s_n(a, q) (lang/FrobTrace2.tr_pow) and determinant q^n
  (WeilPairDet.det_pow), so by Cayley–Hamilton (WeilPairDet.cayley2)
      (F^n)² − s_n (F^n) + q^n I = 0                                  (char_n)
  i.e. F^n satisfies X² − s_n X + q^n: the Weil polynomial over F_(q^n) is determined by s_n and q^n, as the zeta
  function of lang/ZetaDiv over F_(q^n) requires (tr_n, det_n give the two coefficients).
    tr_n, det_n, char_n
  Lean 4 core plus lang/WeilPairDet; proofs by hand, no axioms.
-/
import lang.WeilPairDet

namespace FrobCharN

open DetChain LibRing FrobTrace2 WeilPairDet

section
variable {R : Type} (K : CRing R)

theorem tr_n (M : M2 R) (a : R) (ha : tr K M = a) (q : R) (hq : det K M = q) (n : Nat) :
    tr K (pow2 K M n) = sN K a q n := by
  rw [tr_pow K M n, ha, hq]

theorem det_n (M : M2 R) (q : R) (hq : det K M = q) (n : Nat) : det K (pow2 K M n) = powR K q n :=
  det_pow K M q hq n

/-- **(F^n)² − s_n F^n + q^n I = 0, entrywise.** -/
theorem char_n (M : M2 R) (a q : R) (ha : tr K M = a) (hq : det K M = q) (n : Nat) :
    K.add (K.add (mul2 K (pow2 K M n) (pow2 K M n)).a (K.neg (K.mul (sN K a q n) (pow2 K M n).a))) (powR K q n) = K.zero
    ∧ K.add (mul2 K (pow2 K M n) (pow2 K M n)).b (K.neg (K.mul (sN K a q n) (pow2 K M n).b)) = K.zero
    ∧ K.add (mul2 K (pow2 K M n) (pow2 K M n)).c (K.neg (K.mul (sN K a q n) (pow2 K M n).c)) = K.zero
    ∧ K.add (K.add (mul2 K (pow2 K M n) (pow2 K M n)).d (K.neg (K.mul (sN K a q n) (pow2 K M n).d))) (powR K q n) = K.zero := by
  rw [← tr_n K M a ha q hq n, ← det_n K M q hq n]
  exact cayley2 K (pow2 K M n)

end

end FrobCharN

#print axioms FrobCharN.tr_n
#print axioms FrobCharN.det_n
#print axioms FrobCharN.char_n
