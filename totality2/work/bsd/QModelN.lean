/-
  bsd/QModelN.lean — T39 (goal G289f, first piece): the congruent-number curve E_n : y² = x(x − n)(x + n) over Q
  with n a parameter (bsd/QModel fixes n = 42486).
    OnEn, NDn           the curve and "away from E[2]" for a rational n
    onE_iff, nd_iff     at n = nQ they are QModel.OnE and TransStep.ND
    kernel_n            x = s², x − n = r²  ⇒  x = x(2Q) for a rational point Q (Kernel2.kernel_gen at n)
  Lean 4 core plus bsd/Kernel2, bsd/TransStep.
-/
import bsd.Kernel2
import bsd.TransStep

namespace QModelN
open DetChain LibRing LibRat QModel

def OnEn (n x y : Q) : Prop := ratR.mul y y = DescentHomFull.f ratR zeroQ n (negQ n) x

def NDn (n x : Q) : Prop := x ≠ zeroQ ∧ sub ratR x n ≠ zeroQ ∧ sub ratR x (negQ n) ≠ zeroQ

theorem onE_iff (x y : Q) : OnEn nQ x y ↔ OnE x y := Iff.rfl

theorem nd_iff (x : Q) : NDn nQ x ↔ TransStep.ND x := Iff.rfl

/-- **The trivial class is 2E (x-level), any rational n ≠ 0.** -/
theorem kernel_n (n x y s r : Q) (hn : n ≠ zeroQ) (o : OnEn n x y) (hs : x = ratR.mul s s)
    (hr : sub ratR x n = ratR.mul r r) (hx : x ≠ zeroQ) (hxn : sub ratR x n ≠ zeroQ) :
    ∃ xq yq w : Q, OnEn n xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
      DoublingGen.x2 ratR zeroQ n (negQ n) xq w = x :=
  Kernel2.kernel_gen ratR rat_noZD invQ mul_invQ Kernel2.two_one_ne n x y s r hn o hs hr hx hxn

end QModelN

#print axioms QModelN.onE_iff
#print axioms QModelN.nd_iff
#print axioms QModelN.kernel_n
