/-
  lib/AOddPerfect4S.lean — T46 shared library (fourth prime of a 4-factor odd perfect number 3^a q^b r^c s^d):
    for each (q, r) where 3/2 · q/(q-1) · r/(r-1) < 2, the fourth prime s is bounded:
      (5, 17): s ≤ 251   (5, 19): s ≤ 89   (5, 23): s ≤ 47   (5, 29): s ≤ 31   (7, 11): s ≤ 23   (7, 13): s ≤ 19
    (each: s ≥ the next prime makes prod p/(p-1) ≤ 2; one Boolean table of prefix products)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect56

namespace LibAOddPerfect4S
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddPerfectSmallOmega LibAPerfectChain LibAOddPerfect56

/-- **4 factors, (p, q, r) = (3, 5, 17): s ≤ 251.** -/
theorem four_5_17_s_le251 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : z.1 = 16) (hw : 256 ≤ w.1)
    (hlen : lenLe [2, 4, 16, 256] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 4, 16, 256] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 256 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

/-- **4 factors, (p, q, r) = (3, 5, 19): s ≤ 89.** -/
theorem four_5_19_s_le89 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : z.1 = 18) (hw : 96 ≤ w.1)
    (hlen : lenLe [2, 4, 18, 96] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 4, 18, 96] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 96 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

/-- **4 factors, (p, q, r) = (3, 5, 23): s ≤ 47.** -/
theorem four_5_23_s_le47 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : z.1 = 22) (hw : 52 ≤ w.1)
    (hlen : lenLe [2, 4, 22, 52] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 4, 22, 52] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 52 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

/-- **4 factors, (p, q, r) = (3, 5, 29): s ≤ 31.** -/
theorem four_5_29_s_le31 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : z.1 = 28) (hw : 36 ≤ w.1)
    (hlen : lenLe [2, 4, 28, 36] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 4, 28, 36] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 36 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

/-- **4 factors, (p, q, r) = (3, 7, 11): s ≤ 23.** -/
theorem four_7_11_s_le23 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 6) (hz : z.1 = 10) (hw : 28 ≤ w.1)
    (hlen : lenLe [2, 6, 10, 28] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 6, 10, 28] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 28 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

/-- **4 factors, (p, q, r) = (3, 7, 13): s ≤ 19.** -/
theorem four_7_13_s_le19 (x y z w : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: w :: L))
    (hc : chainP (x :: y :: z :: w :: L)) (hx : x.1 = 2) (hy : y.1 = 6) (hz : z.1 = 12) (hw : 22 ≤ w.1)
    (hlen : lenLe [2, 6, 12, 22] (x :: y :: z :: w :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: w :: L)) ≠ 2 * ((nval (x :: y :: z :: w :: L) : Nat) : Int) :=
  finish [2, 6, 12, 22] x (y :: z :: w :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm, Nat.le_of_eq hz.symm,
     bound_chain 22 [] (w :: L) trivial hp.2.2.2 hc.2.2.2 hw hlen⟩ hlen (by decide)

end LibAOddPerfect4S

#print axioms LibAOddPerfect4S.four_5_17_s_le251
#print axioms LibAOddPerfect4S.four_5_19_s_le89
#print axioms LibAOddPerfect4S.four_5_23_s_le47
#print axioms LibAOddPerfect4S.four_5_29_s_le31
#print axioms LibAOddPerfect4S.four_7_11_s_le23
#print axioms LibAOddPerfect4S.four_7_13_s_le19
