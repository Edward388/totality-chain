/-
  ns/NonlinSum2.lean — T37 goal G795cnB-S4e2b (the l^1 sum of the triad bounds of the bilinear form): with
  gw L q = |q|_1 L_q (ns/NonlinSum) and Lv = 0 off the box,
      sum_{k in box} sum_{p in box} triB2 Lu Lv k p <= 2 (sum Lu)(sum gw Lv)
  (the two-argument form of ns/NonlinSum.sum_le, by the convolution bound ns/ShiftSum.conv_le).
    triB2_eq     triB2 Lu Lv k p = 2 Lu_p gw Lv (k - p)
    sum_le2      the statement
  Lean 4 core plus ns/NonlinSum, ns/NonlinB. Proofs by hand.
-/
import ns.NonlinSum
import ns.NonlinB

namespace NonlinSum2
open LibRat LibRing GalerkinQ FlatV BdLip CxBd VsumBd NonlinB ShiftSum LsumPerm NonlinSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem triB2_eq (Lu Lv : K3 → Q) (k p : K3) :
    triB2 Lu Lv k p = A (M (Lu p) (gw Lv (ksub k p))) (M (Lu p) (gw Lv (ksub k p))) := by
  unfold triB2 gw
  generalize qAbs (ksub k p).1 = a
  generalize qAbs (ksub k p).2.1 = b
  generalize qAbs (ksub k p).2.2 = c
  generalize Lu p = x
  generalize Lv (ksub k p) = y
  lib_ring

/-- **The l^1 sum of the triad bounds of the bilinear form.** -/
theorem sum_le2 (R : Nat) (Lu Lv : K3 → Q) (hLu : ∀ q, ratPos.nn (Lu q)) (hLv : ∀ q, ratPos.nn (Lv q))
    (hs : ∀ q, inBox R q = false → Lv q = ratR.zero) :
    ratPos.nn (A (A (M (lsumK Lu (box R)) (lsumK (gw Lv) (box R))) (M (lsumK Lu (box R)) (lsumK (gw Lv) (box R))))
      (N (lsumK (fun k => qsum (box R) (triB2 Lu Lv k)) (box R)))) := by
  have inner : ∀ k, qsum (box R) (triB2 Lu Lv k)
      = A (lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) :=
    fun k => (qsum_lsum (triB2 Lu Lv k) (box R)).trans
      ((lsum_congr _ (fun p => A (M (Lu p) (gw Lv (ksub k p))) (M (Lu p) (gw Lv (ksub k p))))
        (fun p => triB2_eq Lu Lv k p) (box R)).trans
        (lsum_add (fun p => M (Lu p) (gw Lv (ksub k p))) (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)))
  have e : lsumK (fun k => qsum (box R) (triB2 Lu Lv k)) (box R)
      = A (lsumK (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R))
          (lsumK (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R)) :=
    (lsum_congr _ _ inner (box R)).trans
      (lsum_add (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R))
        (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R))
  rw [e]
  have c := conv_le R Lu (gw Lv) hLu (gw_nn Lv hLv) (gw_supp R Lv hs)
  exact ShiftSum.nn_eq _ (A (A (M (lsumK Lu (box R)) (lsumK (gw Lv) (box R)))
      (N (lsumK (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R))))
    (A (M (lsumK Lu (box R)) (lsumK (gw Lv) (box R)))
      (N (lsumK (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R))))) (by
      generalize M (lsumK Lu (box R)) (lsumK (gw Lv) (box R)) = X
      generalize lsumK (fun k => lsumK (fun p => M (Lu p) (gw Lv (ksub k p))) (box R)) (box R) = Y
      lib_ring) (ratPos.nn_add _ _ c c)

end NonlinSum2

#print axioms NonlinSum2.triB2_eq
#print axioms NonlinSum2.sum_le2
