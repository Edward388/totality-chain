/-
  ns/SConv.lean — T37 goal G795cnR3-S3d-2 (the s-weighted convolution bound of the Y chain): for L, g >= 0 with g
  vanishing outside the box and the l1 weight s of ns/SW1,
      sum_k s(k) sum_p L_p g(k - p) <= (sum s(p) L_p)(sum g) + (sum L)(sum s(q) g_q),
  from s(k) <= s(p) + s(k - p) (SW1.sw_tri) and the convolution bound ns/ShiftSum.conv_le applied to the weighted
  factors; the same proof as ns/WConv.wconv with the weight s and constant 1 in place of |k|^2 and 2.
    sconv
  Lean 4 core plus ns/SW1. Proofs by hand.
-/
import ns.SW1

namespace SConv
open LibRat LibRing GalerkinQ FlatV ShiftSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The s-weighted convolution bound.** -/
theorem sconv (R : Nat) (L g : K3 → Q) (hL : ∀ q, ratPos.nn (L q)) (hg : ∀ q, ratPos.nn (g q))
    (hs : ∀ q, inBox R q = false → g q = ratR.zero) :
    ratPos.nn (A (A (M (lsumK (fun p => M (SW1.sw p) (L p)) (box R)) (lsumK g (box R)))
        (M (lsumK L (box R)) (lsumK (fun q => M (SW1.sw q) (g q)) (box R))))
      (N (lsumK (fun k => M (SW1.sw k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))) (box R)))) := by
  have hk := fun q => SW1.sw_nn q
  have pt : ∀ k, ratPos.nn (A (A (lsumK (fun p => M (M (SW1.sw p) (L p)) (g (ksub k p))) (box R))
      (lsumK (fun p => M (L p) (M (SW1.sw (ksub k p)) (g (ksub k p)))) (box R)))
      (N (M (SW1.sw k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))))) := fun k => by
    rw [← lsum_mul (SW1.sw k) (fun p => M (L p) (g (ksub k p))) (box R), ← WConv.lsum_add2]
    apply lsum_le
    intro p
    have t := SW1.sw_tri k p
    have w := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (hL p) (hg (ksub k p))) t
    exact nn_eq _ _ (by
      generalize SW1.sw p = a
      generalize SW1.sw (ksub k p) = b
      generalize SW1.sw k = c
      generalize L p = l
      generalize g (ksub k p) = x
      lib_ring) w
  have outer := lsum_le _ _ pt (box R)
  rw [WConv.lsum_add2] at outer
  have c1 := conv_le R (fun p => M (SW1.sw p) (L p)) g
    (fun p => ratPos.nn_mul _ _ (hk p) (hL p)) hg hs
  have c2 := conv_le R L (fun q => M (SW1.sw q) (g q)) hL
    (fun q => ratPos.nn_mul _ _ (hk q) (hg q))
    (fun q hq => by rw [hs q hq]; show M (SW1.sw q) ratR.zero = ratR.zero; lib_ring)
  revert outer c1 c2
  generalize lsumK (fun k => lsumK (fun p => M (M (SW1.sw p) (L p)) (g (ksub k p))) (box R)) (box R) = S1
  generalize lsumK (fun k => lsumK (fun p => M (L p) (M (SW1.sw (ksub k p)) (g (ksub k p)))) (box R)) (box R) = S2
  generalize lsumK (fun k => M (SW1.sw k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))) (box R) = T
  generalize M (lsumK (fun p => M (SW1.sw p) (L p)) (box R)) (lsumK g (box R)) = P1
  generalize M (lsumK L (box R)) (lsumK (fun q => M (SW1.sw q) (g q)) (box R)) = P2
  intro outer c1 c2
  exact nn_eq _ (A (A (A P1 (N S1)) (A P2 (N S2))) (A (A S1 S2) (N T))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ c1 c2) outer)

end SConv

#print axioms SConv.sconv
