/-
  lib/AOddPerfect56.lean — T46 shared library (odd perfect numbers with 5 or 6 prime factors: bounds on q and r):
    finish            the table step of not_perfect_of_allLe (prefix products checked by one Boolean table)
    six_q_le11        6 increasing primes, p = 3, q ≥ 13  ⇒  not perfect   (so q ∈ {5, 7, 11})
    five_35_r_le41, five_37_r_le19, five_311_r_le13      5 primes, (p, q) = (3, 5), (3, 7), (3, 11): r ≤ 41, 19, 13
    six_35_r_le53, six_37_r_le23, six_311_r_le17         6 primes: r ≤ 53, 23, 17
    (each: the smallest admissible continuation already has prod p/(p-1) < 2; gaps between the listed primes by compB tables)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectChain

namespace LibAOddPerfect56
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddPerfectSmallOmega LibAPerfectChain LibAPowCycle

theorem finish (B : List Nat) (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (hpos : allL (fun b => 1 ≤ b) B) (ha : allLe B (x :: L)) (hlen : lenLe B (x :: L))
    (htab : allBelow (fun k => Nat.ble (ppP B k) (2 * qqP B k)) B.length = true) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) := by
  apply not_perfect_of_allLe B x L hp hc hpos ha hlen
  rw [ppT_eq, qqT_eq]
  exact Nat.le_of_ble_eq_true (allBelow_spec _ _ htab _ (len_le _ _ hlen))

/-- **A 6-factor odd perfect number p < q < ... has q ≤ 11.** -/
theorem six_q_le11 (x y : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: L)) (hc : chainP (x :: y :: L))
    (hx : x.1 = 2) (hy : 12 ≤ y.1) (hlen : lenLe [2, 12, 16, 18, 22, 28] (x :: y :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: L)) ≠ 2 * ((nval (x :: y :: L) : Nat) : Int) :=
  finish [2, 12, 16, 18, 22, 28] x (y :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, bound_chain 12 [16, 18, 22, 28] (y :: L)
      ⟨gap1216, gap1618, gap1822, gap_of_gapB 22 5 (by decide), trivial⟩ hp.2 hc.2 hy hlen⟩ hlen (by decide)

/-- **5 factors, (p, q) = (3, 5): r ≤ 41.** -/
theorem five_35_r_le41 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : 42 ≤ z.1)
    (hlen : lenLe [2, 4, 42, 46, 52] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 4, 42, 46, 52] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 42 [46, 52] (z :: L) ⟨gap_of_gapB 42 3 (by decide), gap_of_gapB 46 5 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

/-- **5 factors, (p, q) = (3, 7): r ≤ 19.** -/
theorem five_37_r_le19 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 6) (hz : 22 ≤ z.1)
    (hlen : lenLe [2, 6, 22, 28, 30] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 6, 22, 28, 30] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 22 [28, 30] (z :: L) ⟨gap_of_gapB 22 5 (by decide), gap_of_gapB 28 1 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

/-- **5 factors, (p, q) = (3, 11): r ≤ 13.** -/
theorem five_311_r_le13 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 10) (hz : 16 ≤ z.1)
    (hlen : lenLe [2, 10, 16, 18, 22] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 10, 16, 18, 22] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 16 [18, 22] (z :: L) ⟨gap_of_gapB 16 1 (by decide), gap_of_gapB 18 3 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

/-- **6 factors, (p, q) = (3, 5): r ≤ 53.** -/
theorem six_35_r_le53 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : 58 ≤ z.1)
    (hlen : lenLe [2, 4, 58, 60, 66, 70] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 4, 58, 60, 66, 70] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 58 [60, 66, 70] (z :: L) ⟨gap_of_gapB 58 1 (by decide), gap_of_gapB 60 5 (by decide), gap_of_gapB 66 3 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

/-- **6 factors, (p, q) = (3, 7): r ≤ 23.** -/
theorem six_37_r_le23 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 6) (hz : 28 ≤ z.1)
    (hlen : lenLe [2, 6, 28, 30, 36, 40] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 6, 28, 30, 36, 40] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 28 [30, 36, 40] (z :: L) ⟨gap_of_gapB 28 1 (by decide), gap_of_gapB 30 5 (by decide), gap_of_gapB 36 3 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

/-- **6 factors, (p, q) = (3, 11): r ≤ 17.** -/
theorem six_311_r_le17 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 10) (hz : 18 ≤ z.1)
    (hlen : lenLe [2, 10, 18, 22, 28, 30] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) :=
  finish [2, 10, 18, 22, 28, 30] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 18 [22, 28, 30] (z :: L) ⟨gap_of_gapB 18 3 (by decide), gap_of_gapB 22 5 (by decide), gap_of_gapB 28 1 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩ hlen (by decide)

end LibAOddPerfect56

#print axioms LibAOddPerfect56.finish
#print axioms LibAOddPerfect56.six_q_le11
#print axioms LibAOddPerfect56.five_35_r_le41
#print axioms LibAOddPerfect56.five_37_r_le19
#print axioms LibAOddPerfect56.five_311_r_le13
#print axioms LibAOddPerfect56.six_35_r_le53
#print axioms LibAOddPerfect56.six_37_r_le23
#print axioms LibAOddPerfect56.six_311_r_le17
