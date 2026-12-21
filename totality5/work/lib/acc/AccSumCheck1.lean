/-
  lib/acc/AccSumCheck1.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P4): one round of
  the sum check over any commutative ring without zero divisors and a list of distinct points (e.g. GF(2^f)). The
  prover claims c = sum over H of h(a) for the true polynomial h (d+1 coefficients) and sends g (d+1 coefficients);
  the verifier checks sum over H of g(a) = c and continues with the claim g(r) at a random point r. If the claim c is
  false and the check passes, then g ≠ h, so g(r) = h(r) at most d points of the point list (sc_round): the error
  of one round is at most d out of the number of points.
    sumE, sub_eq, sumE_congr, ev_eq_of_allZ, sc_round
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNegGap
import lib.Interp

namespace LibAccSumCheck1
open DetChain LibRing LibPoly LibAccNWDesign

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- Sum of the values of p over the points H. -/
def sumE (p : List R) : List R → R
  | [] => K.zero
  | a :: H => K.add (ev K p a) (sumE p H)

omit [DecidableEq R] in
theorem sub_eq (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b := by
  have e : a = K.add (K.add a (K.neg b)) b := by lib_ring
  rw [e, h]
  lib_ring

omit [DecidableEq R] in
theorem sumE_congr (p q : List R) (hpq : ∀ x, ev K p x = ev K q x) : ∀ H : List R, sumE K p H = sumE K q H
  | [] => rfl
  | a :: H => by
    show K.add (ev K p a) (sumE K p H) = K.add (ev K q a) (sumE K q H)
    rw [hpq a, sumE_congr p q hpq H]

omit [DecidableEq R] in
theorem ev_eq_of_allZ (p q : List R) (h : AllZ K (diffP K p q)) (x : R) : ev K p x = ev K q x := by
  have e := ev_diff K x p q
  rw [LibInterp.ev_allZ K _ h x] at e
  exact sub_eq K _ _ e.symm

/-- **Soundness of one sum-check round.** -/
theorem sc_round (hK : NoZD K) (d : Nat) (g h H els : List R) (c : R) (hd : Dist els)
    (hg : g.length = d + 1) (hh : h.length = d + 1) (hc : sumE K g H = c) (hf : sumE K h H ≠ c) :
    (agr K g h els).length ≤ d := by
  have hne : ¬ AllZ K (diffP K g h) := fun hz =>
    hf (by rw [← hc]; exact (sumE_congr K g h (ev_eq_of_allZ K g h hz) H).symm)
  exact Nat.le_of_lt_succ (nw_design K hK (d + 1) g h els hd hg hh hne)

end LibAccSumCheck1

#print axioms LibAccSumCheck1.sub_eq
#print axioms LibAccSumCheck1.sumE_congr
#print axioms LibAccSumCheck1.ev_eq_of_allZ
#print axioms LibAccSumCheck1.sc_round
