/-
  bsd/AffPt.lean — BSD goal T39F-E1c-4 (the case Z ≠ 0): a point [X : Y : Z] of E(K) with Z ≠ 0 is Z·[x : y : 1]
  (bsd/AffRep) and, since eqE is homogeneous of degree 3, Z³·eqE(x, y, 1) = 0, so (x, y) lies on the affine curve.
    eval_scale_g  eqE(t x, t y, t) = t³ eqE(x, y, 1) over any commutative ring
    aff_pt        the statement
  Lean 4 core plus bsd/KInt, bsd/AffRep. Proofs by hand.
-/
import bsd.KInt
import bsd.AffRep

namespace AffPt
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval KInt KDom

/-- **eqE is homogeneous of degree 3** (over any commutative ring). -/
theorem eval_scale_g {R : Type} (K : CRing R) (ofI : Int → R) (E : WCurve) (t x y : R) :
    evalG K.add K.mul K.zero K.one ofI (eqE E) [K.mul t x, K.mul t y, K.mul t K.one]
      = K.mul t (K.mul t (K.mul t (evalG K.add K.mul K.zero K.one ofI (eqE E) [x, y, K.one]))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (ofI (1)) (K.mul K.one (K.mul (K.mul (K.mul K.one (K.mul t y)) (K.mul t y)) (K.mul (K.mul K.one (K.mul t K.one)) K.one))))) (K.mul (ofI (E.a1)) (K.mul (K.mul K.one (K.mul t x)) (K.mul (K.mul K.one (K.mul t y)) (K.mul (K.mul K.one (K.mul t K.one)) K.one))))) (K.mul (ofI (E.a3)) (K.mul K.one (K.mul (K.mul K.one (K.mul t y)) (K.mul (K.mul (K.mul K.one (K.mul t K.one)) (K.mul t K.one)) K.one))))) (K.mul (ofI (-1)) (K.mul (K.mul (K.mul (K.mul K.one (K.mul t x)) (K.mul t x)) (K.mul t x)) (K.mul K.one (K.mul K.one K.one))))) (K.mul (ofI (-E.a2)) (K.mul (K.mul (K.mul K.one (K.mul t x)) (K.mul t x)) (K.mul K.one (K.mul (K.mul K.one (K.mul t K.one)) K.one))))) (K.mul (ofI (-E.a4)) (K.mul (K.mul K.one (K.mul t x)) (K.mul K.one (K.mul (K.mul (K.mul K.one (K.mul t K.one)) (K.mul t K.one)) K.one))))) (K.mul (ofI (-E.a6)) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul (K.mul K.one (K.mul t K.one)) (K.mul t K.one)) (K.mul t K.one)) K.one))))) = K.mul t (K.mul t (K.mul t (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (ofI (1)) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (E.a1)) (K.mul (K.mul K.one x) (K.mul (K.mul K.one y) (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (E.a3)) (K.mul K.one (K.mul (K.mul K.one y) (K.mul (K.mul (K.mul K.one K.one) K.one) K.one))))) (K.mul (ofI (-1)) (K.mul (K.mul (K.mul (K.mul K.one x) x) x) (K.mul K.one (K.mul K.one K.one))))) (K.mul (ofI (-E.a2)) (K.mul (K.mul (K.mul K.one x) x) (K.mul K.one (K.mul (K.mul K.one K.one) K.one))))) (K.mul (ofI (-E.a4)) (K.mul (K.mul K.one x) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) K.one))))) (K.mul (ofI (-E.a6)) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul (K.mul K.one K.one) K.one) K.one) K.one)))))))
  lib_ring

/-- **A point of E(K) with Z ≠ 0 comes from an affine point.** -/
theorem aff_pt (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (E : WCurve)
    (X Y Z : QP) (hP : PtE g E [X, Y, Z]) (hZn : Z ≠ []) :
    ∃ x y, KElt g x ∧ KElt g y ∧ X = kmul g Z x ∧ Y = kmul g Z y ∧ evalK g (eqE E) [x, y, kone g] = [] := by
  have hX : KElt g X := hP.1.2.1 X (List.Mem.head _)
  have hY : KElt g Y := hP.1.2.1 Y (List.Mem.tail _ (List.Mem.head _))
  have hZ : KElt g Z := hP.1.2.1 Z (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hev : evalK g (eqE E) [X, Y, Z] = [] := hP.2 (eqE E) (List.Mem.head _)
  obtain ⟨x, y, hx, hy, ex, ey⟩ := AffRep.aff_rep g n hg hg1 hnf X Y Z hX hY hZ hZn
  refine ⟨x, y, hx, hy, ex, ey, ?_⟩
  have e := eval_val g n hg hg1 (eqE E)
    [(kRing g n hg hg1).mul ⟨Z, hZ⟩ ⟨x, hx⟩, (kRing g n hg hg1).mul ⟨Z, hZ⟩ ⟨y, hy⟩,
     (kRing g n hg hg1).mul ⟨Z, hZ⟩ (kRing g n hg hg1).one]
  rw [eval_scale_g (kRing g n hg hg1) (kofIntK g n hg hg1) E ⟨Z, hZ⟩ ⟨x, hx⟩ ⟨y, hy⟩] at e
  have e3 : evalK g (eqE E) [kmul g Z x, kmul g Z y, kmul g Z (kone g)] = [] := by
    rw [kmul_one g n hg hg1 Z hZ, ← ex, ← ey]
    exact hev
  have e1 := eval_val g n hg hg1 (eqE E) [⟨x, hx⟩, ⟨y, hy⟩, (kRing g n hg hg1).one]
  cases dom g n hg hg1 hnf ⟨Z, hZ⟩ _ (Subtype.ext (e.trans e3)) with
  | inl h => exact (hZn h).elim
  | inr h =>
    cases dom g n hg hg1 hnf ⟨Z, hZ⟩ _ (Subtype.ext h) with
    | inl h => exact (hZn h).elim
    | inr h =>
      cases dom g n hg hg1 hnf ⟨Z, hZ⟩ _ (Subtype.ext h) with
      | inl h => exact (hZn h).elim
      | inr h => exact e1.symm.trans h

end AffPt

#print axioms AffPt.eval_scale_g
#print axioms AffPt.aff_pt
