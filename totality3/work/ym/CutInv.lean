/-
  ym/CutInv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7f): the kernel of a slice with the polynomial weight
  of ym/PolySg is invariant under the sums over the configurations.
    cut_pn   z ↦ g(z) W(x, z) pow_g(m, z, y) is a polynomial of degree dk (dk 4 M) M' + 2 dgr in every link, pow_g the powers of W
             with the weight g on the intermediate points
    cut_ri   **its sum over the configurations is invariant under the right translations**, when the sums over one link are invariant
             for the polynomials of that degree
  This is the hypothesis hR of HolCut.shiftc for the slice.  It fails for the indicator of ym/SliceCut, which is not a polynomial.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GqPoly
import ym.SliceLoss
import ym.LargeCut

namespace CutInv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss
open SU2Char (cN)
open LargeCut (ws)
open PolySg (gq)
open GqPoly (dk gq_pn)

section
variable (n v : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (N : Nat)
variable (w1 : Un ratR → Q) (l1 : List (Un ratR)) (ρ : Q) (M M' : Nat)

/-- **the kernel with the polynomial weight is a polynomial in the intermediate point** -/
theorem cut_pn (m : Nat) (x y : Cf ratR n) :
    PN (dk (dk 4 M) M' + (dgr a b L P N + dgr a b L P N)) n
      (fun z => ratR.mul (gq n P ρ M M' z) (ratR.mul ((Wt n v s t a b L P N w1 l1) x z) (pow ratR (ws ratR (wn w1 n) (gq n P ρ M M')) (Wt n v s t a b L P N w1 l1) (ln l1 n) m z y))) := by
  have tW : TK (dgr a b L P N) n (Wt n v s t a b L P N w1 l1) := SliceTK.tk_W n v s t _ _ (SliceTK.tk_po n 4 _ (SliceTK.tk_ax n a b L P) _) _ _
  exact pn_mu _ _ n _ _ (gq_pn n P ρ M M') (pn_mu _ _ n _ _ (tk_y _ n _ x tW) (tk_x _ n _ y (tk_pow n _ (ln l1 n) _ _ tW m)))

variable (E : Nat) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f)
  (hE : dk (dk 4 M) M' + (dgr a b L P N + dgr a b L P N) ≤ E)

include hq hE in
/-- **the invariance which HolCut.shiftc asks for** -/
theorem cut_ri (m : Nat) (x y : Cf ratR n) :
    Ri ratR (cfG ratR n) (wn w1 n) (ln l1 n)
      (fun z => ratR.mul (gq n P ρ M M' z) (ratR.mul ((Wt n v s t a b L P N w1 l1) x z) (pow ratR (ws ratR (wn w1 n) (gq n P ρ M M')) (Wt n v s t a b L P N w1 l1) (ln l1 n) m z y))) :=
  (conf w1 l1 E hq n _ (pn_le _ E hE n _ (cut_pn n v s t a b L P N w1 l1 ρ M M' m x y))).1
end

end CutInv

#print axioms CutInv.cut_pn
#print axioms CutInv.cut_ri
