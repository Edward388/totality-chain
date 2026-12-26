/-
  ns/MidConv.lean — T37 goal G795cnB2-S5a (convexity at the midpoint, toward MidSmall): for the Crank-Nicolson
  midpoint m = (a + b)/2, |m_k|^2 <= (|a_k|^2 + |b_k|^2)/2 for each mode, hence on any list of modes
      E(m) <= (E(a) + E(b))/2,  E = sum |k|^2 |.|^2.
  So if both ends of a step have small enstrophy so has the midpoint: a large midpoint forces a large end.
    conv1        h (x^2 + y^2) - (h (x + y))^2 = h^2 (x - y)^2 >= 0 when (1 + 1) h = 1
    vconv        the same for a vector mode (six real components)
    mid_enst     the weighted list sum
  Lean 4 core plus ns/EnstStep3, ns/CNZero. Proofs by hand.
-/
import ns.EnstStep3
import ns.CNZero

namespace MidConv
open LibRat LibRing GalerkinQ GalerkinCN FlatV

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Convexity of the square at the midpoint (2 h = 1).** -/
theorem conv1 (h x y : Q) (e : M (A ratR.one ratR.one) h = ratR.one) :
    ratPos.nn (A (M h (A (M x x) (M y y))) (N (M (M h (A x y)) (M h (A x y))))) := by
  have k1 : A (M h (A (M x x) (M y y))) (N (M (M h (A x y)) (M h (A x y))))
      = A (M (M h h) (M (A x (N y)) (A x (N y)))) (M (M h (A ratR.one (N (M (A ratR.one ratR.one) h)))) (A (M x x) (M y y))) := by
    lib_ring
  rw [e] at k1
  have k2 : A (M (M h h) (M (A x (N y)) (A x (N y)))) (M (M h (A ratR.one (N ratR.one))) (A (M x x) (M y y)))
      = M (M h h) (M (A x (N y)) (A x (N y))) := by lib_ring
  exact PpLip.nn_eq (k1.trans k2) (ratPos.nn_mul _ _ (ratPos.nn_sq h) (ratPos.nn_sq (A x (N y))))

/-- **Convexity for one vector mode.** -/
theorem vconv (a b : V) :
    ratPos.nn (A (M halfQ (A (vnorm2 a) (vnorm2 b))) (N (vnorm2 (vsc halfQ (vadd a b))))) := by
  show ratPos.nn (A (M halfQ (A (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))) (A (A (A (M b.x.re b.x.re) (M b.x.im b.x.im)) (A (M b.y.re b.y.re) (M b.y.im b.y.im))) (A (M b.z.re b.z.re) (M b.z.im b.z.im))))) (N (A (A (A (M (M halfQ (A a.x.re b.x.re)) (M halfQ (A a.x.re b.x.re))) (M (M halfQ (A a.x.im b.x.im)) (M halfQ (A a.x.im b.x.im)))) (A (M (M halfQ (A a.y.re b.y.re)) (M halfQ (A a.y.re b.y.re))) (M (M halfQ (A a.y.im b.y.im)) (M halfQ (A a.y.im b.y.im))))) (A (M (M halfQ (A a.z.re b.z.re)) (M halfQ (A a.z.re b.z.re))) (M (M halfQ (A a.z.im b.z.im)) (M halfQ (A a.z.im b.z.im)))))))
  have e : M (A ratR.one ratR.one) halfQ = ratR.one := CNZero.two_half
  exact PpLip.nn_eq (show A (M halfQ (A (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))) (A (A (A (M b.x.re b.x.re) (M b.x.im b.x.im)) (A (M b.y.re b.y.re) (M b.y.im b.y.im))) (A (M b.z.re b.z.re) (M b.z.im b.z.im))))) (N (A (A (A (M (M halfQ (A a.x.re b.x.re)) (M halfQ (A a.x.re b.x.re))) (M (M halfQ (A a.x.im b.x.im)) (M halfQ (A a.x.im b.x.im)))) (A (M (M halfQ (A a.y.re b.y.re)) (M halfQ (A a.y.re b.y.re))) (M (M halfQ (A a.y.im b.y.im)) (M halfQ (A a.y.im b.y.im))))) (A (M (M halfQ (A a.z.re b.z.re)) (M halfQ (A a.z.re b.z.re))) (M (M halfQ (A a.z.im b.z.im)) (M halfQ (A a.z.im b.z.im)))))) = A (A (A (A (A (A (M halfQ (A (M a.x.re a.x.re) (M b.x.re b.x.re))) (N (M (M halfQ (A a.x.re b.x.re)) (M halfQ (A a.x.re b.x.re))))) (A (M halfQ (A (M a.x.im a.x.im) (M b.x.im b.x.im))) (N (M (M halfQ (A a.x.im b.x.im)) (M halfQ (A a.x.im b.x.im)))))) (A (M halfQ (A (M a.y.re a.y.re) (M b.y.re b.y.re))) (N (M (M halfQ (A a.y.re b.y.re)) (M halfQ (A a.y.re b.y.re)))))) (A (M halfQ (A (M a.y.im a.y.im) (M b.y.im b.y.im))) (N (M (M halfQ (A a.y.im b.y.im)) (M halfQ (A a.y.im b.y.im)))))) (A (M halfQ (A (M a.z.re a.z.re) (M b.z.re b.z.re))) (N (M (M halfQ (A a.z.re b.z.re)) (M halfQ (A a.z.re b.z.re)))))) (A (M halfQ (A (M a.z.im a.z.im) (M b.z.im b.z.im))) (N (M (M halfQ (A a.z.im b.z.im)) (M halfQ (A a.z.im b.z.im))))) by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (conv1 halfQ _ _ e) (conv1 halfQ _ _ e)) (conv1 halfQ _ _ e)) (conv1 halfQ _ _ e)) (conv1 halfQ _ _ e))
      (conv1 halfQ _ _ e))

/-- **E(m) <= (E(a) + E(b))/2 on any list of modes.** -/
theorem mid_enst (a b : K3 → V) : ∀ l : List K3,
    ratPos.nn (A (M halfQ (A (lsumK (fun k => M (k2 k) (vnorm2 (a k))) l) (lsumK (fun k => M (k2 k) (vnorm2 (b k))) l)))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (mid a b k))) l)))
  | [] => PpLip.nn_eq (show A (M halfQ (A ratR.zero ratR.zero)) (N ratR.zero) = ratR.zero by lib_ring) ratPos.nn_zero
  | k :: l => by
    have ih := mid_enst a b l
    have mk := ratPos.nn_mul _ _ (GridCoer.k2_nn k) (vconv (a k) (b k))
    show ratPos.nn (A (M halfQ (A (A (M (k2 k) (vnorm2 (a k))) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) l))
      (A (M (k2 k) (vnorm2 (b k))) (lsumK (fun k => M (k2 k) (vnorm2 (b k))) l))))
      (N (A (M (k2 k) (vnorm2 (vsc halfQ (vadd (a k) (b k))))) (lsumK (fun k => M (k2 k) (vnorm2 (mid a b k))) l))))
    revert ih mk
    generalize lsumK (fun k => M (k2 k) (vnorm2 (a k))) l = Ea
    generalize lsumK (fun k => M (k2 k) (vnorm2 (b k))) l = Eb
    generalize lsumK (fun k => M (k2 k) (vnorm2 (mid a b k))) l = Em
    generalize vnorm2 (vsc halfQ (vadd (a k) (b k))) = vm
    generalize vnorm2 (a k) = va
    generalize vnorm2 (b k) = vb
    generalize k2 k = w
    intro ih mk
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ mk ih)

end MidConv

#print axioms MidConv.conv1
#print axioms MidConv.vconv
#print axioms MidConv.mid_enst
