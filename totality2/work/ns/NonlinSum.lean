/-
  ns/NonlinSum.lean — T37 goal G795cnB-S3c (the l^1 sum of the triad bounds): for L >= 0 vanishing outside the box,
      sum_{k in box} sum_{p in box} triB L k p <= 2 (sum_p L_p) (sum_q |q|_1 L_q),
  where triB L k p = 2 |k - p|_1 L_p L_{k-p} is the triad bound of ns/NonlinBd. With ns/NonlinBd.vbd_nonlin the
  nonlinearity N(u) is bounded componentwise in l^1 by 8 |L|_1 |L|_{1,1} (the Wiener-algebra estimate).
    gw          q -> |q|_1 L_q
    triB_eq     triB L k p = 2 L_p gw(k - p)
    gw_nn, gw_supp
    sum_le      the statement
  Lean 4 core plus ns/NonlinBd, ns/ShiftSum. Proofs by hand.
-/
import ns.NonlinBd
import ns.ShiftSum

namespace NonlinSum
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinBd ShiftSum LsumPerm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- q -> |q|_1 L_q. -/
def gw (L : K3 → Q) (q : K3) : Q :=
  A (A (M (qAbs q.1) (L q)) (M (qAbs q.2.1) (L q))) (M (qAbs q.2.2) (L q))

theorem triB_eq (L : K3 → Q) (k p : K3) :
    triB L k p = A (M (L p) (gw L (ksub k p))) (M (L p) (gw L (ksub k p))) := by
  unfold triB gw
  generalize qAbs (ksub k p).1 = a
  generalize qAbs (ksub k p).2.1 = b
  generalize qAbs (ksub k p).2.2 = c
  generalize L p = x
  generalize L (ksub k p) = y
  lib_ring

theorem gw_nn (L : K3 → Q) (hL : ∀ q, ratPos.nn (L q)) (q : K3) : ratPos.nn (gw L q) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (nn_nat _) (hL q)) (ratPos.nn_mul _ _ (nn_nat _) (hL q)))
    (ratPos.nn_mul _ _ (nn_nat _) (hL q))

theorem gw_supp (R : Nat) (L : K3 → Q) (hs : ∀ q, inBox R q = false → L q = ratR.zero) (q : K3)
    (hq : inBox R q = false) : gw L q = ratR.zero := by
  unfold gw
  rw [hs q hq]
  generalize qAbs q.1 = a
  generalize qAbs q.2.1 = b
  generalize qAbs q.2.2 = c
  lib_ring

/-- **The l^1 sum of the triad bounds.** -/
theorem sum_le (R : Nat) (L : K3 → Q) (hL : ∀ q, ratPos.nn (L q))
    (hs : ∀ q, inBox R q = false → L q = ratR.zero) :
    ratPos.nn (A (A (M (lsumK L (box R)) (lsumK (gw L) (box R))) (M (lsumK L (box R)) (lsumK (gw L) (box R))))
      (N (lsumK (fun k => qsum (box R) (triB L k)) (box R)))) := by
  have inner : ∀ k, qsum (box R) (triB L k)
      = A (lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) :=
    fun k => (qsum_lsum (triB L k) (box R)).trans
      ((lsum_congr _ (fun p => A (M (L p) (gw L (ksub k p))) (M (L p) (gw L (ksub k p))))
        (fun p => triB_eq L k p) (box R)).trans
        (lsum_add (fun p => M (L p) (gw L (ksub k p))) (fun p => M (L p) (gw L (ksub k p))) (box R)))
  have e : lsumK (fun k => qsum (box R) (triB L k)) (box R)
      = A (lsumK (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R))
          (lsumK (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R)) :=
    (lsum_congr _ _ inner (box R)).trans
      (lsum_add (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R))
        (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R))
  rw [e]
  have c := conv_le R L (gw L) hL (gw_nn L hL) (gw_supp R L hs)
  exact ShiftSum.nn_eq _ (A (A (M (lsumK L (box R)) (lsumK (gw L) (box R)))
      (N (lsumK (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R))))
    (A (M (lsumK L (box R)) (lsumK (gw L) (box R)))
      (N (lsumK (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R))))) (by
      generalize M (lsumK L (box R)) (lsumK (gw L) (box R)) = X
      generalize lsumK (fun k => lsumK (fun p => M (L p) (gw L (ksub k p))) (box R)) (box R) = Y
      lib_ring) (ratPos.nn_add _ _ c c)

end NonlinSum

#print axioms NonlinSum.gw
#print axioms NonlinSum.triB_eq
#print axioms NonlinSum.gw_nn
#print axioms NonlinSum.gw_supp
#print axioms NonlinSum.sum_le
