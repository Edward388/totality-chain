/-
  ns/WConv.lean — T37 goal G795cnR3-S2a (the |k|^2-weighted convolution bound, first piece of MidRunD): for
  L, g >= 0 with g vanishing outside the box,
      sum_k |k|^2 sum_p L_p g(k - p) <= 2 (sum |p|^2 L_p)(sum g) + 2 (sum L)(sum |q|^2 g_q),
  from |k|^2 <= 2 |p|^2 + 2 |k - p|^2 (k2_tri: 2|y|^2 + 2|x - y|^2 - |x|^2 = |x - 2y|^2) and the convolution bound
  ns/ShiftSum.conv_le applied to the weighted factors.
    qI_sub, k2_mk, k2_tri, lsum_add2, wconv
  Lean 4 core plus ns/ShiftSum, ns/GridCoer (k2_nn, CrossBasis). Proofs by hand.
-/
import ns.ShiftSum
import ns.GridCoer

namespace WConv
open LibRat LibRing GalerkinQ FlatV ShiftSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem qI_sub (a b : Int) : qI (a - b) = A (qI a) (N (qI b)) :=
  show qI (a + -b) = _ from (CrossBasis.qI_add a (-b)).symm.trans (congrArg (addQ (qI a)) (CrossBasis.qI_neg b).symm)

theorem k2_mk (a b c : Int) :
    k2 (a, b, c) = addQ (addQ (mulQ (qI a) (qI a)) (mulQ (qI b) (qI b))) (mulQ (qI c) (qI c)) := by
  show qI (a * a + b * b + c * c) = _
  rw [← CrossBasis.qI_add, ← CrossBasis.qI_add, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul, ← CrossBasis.qI_mul]

/-- **|k|^2 <= 2 |p|^2 + 2 |k - p|^2.** -/
theorem k2_tri (k p : K3) :
    ratPos.nn (A (A (A (k2 p) (k2 p)) (A (k2 (ksub k p)) (k2 (ksub k p)))) (N (k2 k))) := by
  have e1 : k2 (ksub k p) = k2 (k.1 - p.1, k.2.1 - p.2.1, k.2.2 - p.2.2) := rfl
  have e2 : k2 k = k2 (k.1, k.2.1, k.2.2) := rfl
  have e3 : k2 p = k2 (p.1, p.2.1, p.2.2) := rfl
  rw [e1, e2, e3, k2_mk, k2_mk, k2_mk, qI_sub, qI_sub, qI_sub]
  generalize qI k.1 = x1
  generalize qI k.2.1 = x2
  generalize qI k.2.2 = x3
  generalize qI p.1 = y1
  generalize qI p.2.1 = y2
  generalize qI p.2.2 = y3
  exact nn_eq _ (A (A (M (A x1 (N (A y1 y1))) (A x1 (N (A y1 y1)))) (M (A x2 (N (A y2 y2))) (A x2 (N (A y2 y2)))))
      (M (A x3 (N (A y3 y3))) (A x3 (N (A y3 y3))))) (by
      show A (A (A (A (A (M y1 y1) (M y2 y2)) (M y3 y3)) (A (A (M y1 y1) (M y2 y2)) (M y3 y3)))
          (A (A (A (M (A x1 (N y1)) (A x1 (N y1))) (M (A x2 (N y2)) (A x2 (N y2)))) (M (A x3 (N y3)) (A x3 (N y3))))
            (A (A (M (A x1 (N y1)) (A x1 (N y1))) (M (A x2 (N y2)) (A x2 (N y2)))) (M (A x3 (N y3)) (A x3 (N y3))))))
          (N (A (A (M x1 x1) (M x2 x2)) (M x3 x3))) = _
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (ratPos.nn_sq _))

theorem lsum_add2 (f g : K3 → Q) : ∀ l : List K3, lsumK (fun k => A (f k) (g k)) l = A (lsumK f l) (lsumK g l)
  | [] => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | q :: qs => by
    show A (A (f q) (g q)) (lsumK (fun k => A (f k) (g k)) qs) = A (A (f q) (lsumK f qs)) (A (g q) (lsumK g qs))
    rw [lsum_add2 f g qs]
    generalize f q = a
    generalize g q = b
    generalize lsumK f qs = c
    generalize lsumK g qs = d
    lib_ring

/-- **The weighted convolution bound.** -/
theorem wconv (R : Nat) (L g : K3 → Q) (hL : ∀ q, ratPos.nn (L q)) (hg : ∀ q, ratPos.nn (g q))
    (hs : ∀ q, inBox R q = false → g q = ratR.zero) :
    ratPos.nn (A (A (M (lsumK (fun p => A (M (k2 p) (L p)) (M (k2 p) (L p))) (box R)) (lsumK g (box R)))
        (M (lsumK L (box R)) (lsumK (fun q => A (M (k2 q) (g q)) (M (k2 q) (g q))) (box R))))
      (N (lsumK (fun k => M (k2 k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))) (box R)))) := by
  have hk := fun q => GridCoer.k2_nn q
  have pt : ∀ k, ratPos.nn (A (A (lsumK (fun p => M (A (M (k2 p) (L p)) (M (k2 p) (L p))) (g (ksub k p))) (box R))
      (lsumK (fun p => M (L p) (A (M (k2 (ksub k p)) (g (ksub k p))) (M (k2 (ksub k p)) (g (ksub k p))))) (box R)))
      (N (M (k2 k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))))) := fun k => by
    rw [← lsum_mul (k2 k) (fun p => M (L p) (g (ksub k p))) (box R), ← lsum_add2]
    apply lsum_le
    intro p
    have t := k2_tri k p
    have w := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (hL p) (hg (ksub k p))) t
    exact nn_eq _ _ (by
      generalize k2 p = a
      generalize k2 (ksub k p) = b
      generalize k2 k = c
      generalize L p = l
      generalize g (ksub k p) = x
      lib_ring) w
  have outer := lsum_le _ _ pt (box R)
  rw [lsum_add2] at outer
  have c1 := conv_le R (fun p => A (M (k2 p) (L p)) (M (k2 p) (L p))) g
    (fun p => ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hk p) (hL p)) (ratPos.nn_mul _ _ (hk p) (hL p))) hg hs
  have c2 := conv_le R L (fun q => A (M (k2 q) (g q)) (M (k2 q) (g q))) hL
    (fun q => ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hk q) (hg q)) (ratPos.nn_mul _ _ (hk q) (hg q)))
    (fun q hq => by rw [hs q hq]; show A (M (k2 q) ratR.zero) (M (k2 q) ratR.zero) = ratR.zero; lib_ring)
  revert outer c1 c2
  generalize lsumK (fun k => lsumK (fun p => M (A (M (k2 p) (L p)) (M (k2 p) (L p))) (g (ksub k p))) (box R)) (box R) = S1
  generalize lsumK (fun k => lsumK (fun p => M (L p) (A (M (k2 (ksub k p)) (g (ksub k p))) (M (k2 (ksub k p)) (g (ksub k p)))))
    (box R)) (box R) = S2
  generalize lsumK (fun k => M (k2 k) (lsumK (fun p => M (L p) (g (ksub k p))) (box R))) (box R) = T
  generalize M (lsumK (fun p => A (M (k2 p) (L p)) (M (k2 p) (L p))) (box R)) (lsumK g (box R)) = P1
  generalize M (lsumK L (box R)) (lsumK (fun q => A (M (k2 q) (g q)) (M (k2 q) (g q))) (box R)) = P2
  intro outer c1 c2
  exact nn_eq _ (A (A (A P1 (N S1)) (A P2 (N S2))) (A (A S1 S2) (N T))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ c1 c2) outer)

end WConv

#print axioms WConv.qI_sub
#print axioms WConv.k2_mk
#print axioms WConv.k2_tri
#print axioms WConv.lsum_add2
#print axioms WConv.wconv
