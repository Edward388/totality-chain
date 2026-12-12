/-
  lib/AOddPerfect4Bound.lean — T46 shared library (third prime of a 4-factor odd perfect number):
    four_35_r_le29   p, q, r, s increasing primes with p = 3, q = 5, r ≥ 31  ⇒  3^a 5^b r^c s^d is not perfect
                     (3/2 · 5/4 · 31/30 · 37/36 < 2), so r ≤ 29
    four_37_r_le13   p = 3, q = 7, r ≥ 17  ⇒  not perfect (3/2 · 7/6 · 17/16 · 19/18 < 2), so r ∈ {11, 13}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectChain

namespace LibAOddPerfect4Bound
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddPerfectSmallOmega LibAPerfectChain LibAPowCycle

theorem four_35_r_le29 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 4) (hz : 30 ≤ z.1)
    (hlen : lenLe [2, 4, 30, 36] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) := by
  have ha : allLe [2, 4, 30, 36] (x :: y :: z :: L) :=
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 30 [36] (z :: L) ⟨gap_of_gapB 30 5 (by decide), trivial⟩ hp.2.2 hc.2.2 hz hlen⟩
  apply not_perfect_of_allLe [2, 4, 30, 36] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩ ha hlen
  rw [ppT_eq, qqT_eq]
  exact Nat.le_of_ble_eq_true (allBelow_spec (fun k => Nat.ble (ppP [2, 4, 30, 36] k) (2 * qqP [2, 4, 30, 36] k)) 4
    (by decide) _ (len_le _ _ hlen))

theorem four_37_r_le13 (x y z : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: y :: z :: L))
    (hc : chainP (x :: y :: z :: L)) (hx : x.1 = 2) (hy : y.1 = 6) (hz : 16 ≤ z.1)
    (hlen : lenLe [2, 6, 16, 18] (x :: y :: z :: L)) :
    LibDivFun.sig intR 1 (nval (x :: y :: z :: L)) ≠ 2 * ((nval (x :: y :: z :: L) : Nat) : Int) := by
  have ha : allLe [2, 6, 16, 18] (x :: y :: z :: L) :=
    ⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hy.symm,
     bound_chain 16 [18] (z :: L) ⟨gap1618, trivial⟩ hp.2.2 hc.2.2 hz hlen⟩
  apply not_perfect_of_allLe [2, 6, 16, 18] x (y :: z :: L) hp hc ⟨by decide, by decide, by decide, by decide, trivial⟩ ha hlen
  rw [ppT_eq, qqT_eq]
  exact Nat.le_of_ble_eq_true (allBelow_spec (fun k => Nat.ble (ppP [2, 6, 16, 18] k) (2 * qqP [2, 6, 16, 18] k)) 4
    (by decide) _ (len_le _ _ hlen))

end LibAOddPerfect4Bound

#print axioms LibAOddPerfect4Bound.four_35_r_le29
#print axioms LibAOddPerfect4Bound.four_37_r_le13
