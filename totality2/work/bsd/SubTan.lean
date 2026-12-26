/-
  bsd/SubTan.lean — BSD goal T39F-E1e-7 (the subtraction identity in the tangent case, affine representative):
  for an affine point P = (x, y) with 2y + a1 x + a3 != 0, the doubled point S = 2P = (x3, y3) (tangent slope L)
  and, when x3 != x, the chord through S and -P has slope -L - a1 and gives back P. The chord identities of
  bsd/SubChord (slope2, x4_eq, y4_eq) hold for any slope when the two points agree (L (x - x) = y - y), so any
  value w of the cover at (P, P) satisfies (w, -P) -> P.
    tan_val     the cover's value at (P, P) is the tangent sum, with its slope
    sub_tan     the statement
  Lean 4 core plus bsd/SubChord. Proofs by hand.
-/
import bsd.SubChord

namespace SubTan
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr
  SubChord

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- The tangent slope equation L (2y + a1 x + a3) = 3x^2 + 2 a2 x + a4 - a1 y. -/
def TanEq (E : WCurve) (x y L : Kt g) : Prop :=
  CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
      (kofIntK g n hg hg1 E.a3))
    = CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x))
        (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4))
      (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y))

include hg hg1 in
/-- **The cover's value at (P, P) is the tangent sum** (with a slope L of the tangent). -/
theorem tan_val (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ []) :
    ∃ L : Kt g, TanEq g n hg hg1 E x y L ∧
      PtE g E [(x3E g n hg hg1 E L x x).1, (y3E g n hg hg1 E L x y x).1, kone g] ∧
      MapsTo g (MapsAtO.cov E) ([x, y, CRing.one KR, x, y, CRing.one KR].map Subtype.val)
        [(x3E g n hg hg1 E L x x).1, (y3E g n hg hg1 E L x y x).1, kone g] := by
  have e : Diag9K.sK g n hg hg1 E x y
      = CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
          (kofIntK g n hg hg1 E.a3) := by
    show CRing.add KR (CRing.add KR (CRing.add KR y y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3) = _
    lib_ring
  have hs' : CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
      (kofIntK g n hg hg1 E.a3) ≠ CRing.zero KR := fun z => hs (by rw [e, z]; all_goals rfl)
  obtain ⟨L, hL, pr⟩ := PropK9T.tan_prop g n hg hg1 hnf E x y (Z3Aff6.on_curve g n hg hg1 E x y h) hs'
  have pt := TanPt.tan_pt g n hg hg1 hone E x y L h hL
  exact ⟨L, hL, pt, MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ _
    (MapsScale.val_K g n hg hg1 [x, y, CRing.one KR, x, y, CRing.one KR] _) pt.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [x, y, CRing.one KR, x, y, CRing.one KR] tup)
    (MapsDiag.maps_diag g n hg hg1 hnf hone E x y h hs) pr pt.1.2.2⟩

include hg hg1 in
/-- **2P + (-P) = P in the tangent case (affine representative, 2y + a1 x + a3 != 0, x(2P) != x).** -/
theorem sub_tan (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ [])
    (hd2 : ∀ L : Kt g, TanEq g n hg hg1 E x y L → (x3E g n hg hg1 E L x x).1 ≠ x.1) (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x, y, CRing.one KR, x, y, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x.1, (NegPt.negY g n hg hg1 E x y (CRing.one KR)).1, kone g])
      [x.1, y.1, kone g] := by
  obtain ⟨L, hL, pt, mc⟩ := tan_val g n hg hg1 hnf hone E x y h hs
  have hx := TrivUnit.kelt3 g _ _ _ x.2 y.2 (CRing.one KR).2
  have pw : PropK g w [(x3E g n hg hg1 E L x x).1, (y3E g n hg hg1 E L x y x).1, kone g] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ (TrivSub.kelt_app g _ _ hx hx) hw.1.2.1 pt.1.2.1 hm mc
  -- -P is a point
  have hP : PtE g E [x.1, y.1, (CRing.one KR).1] := ⟨⟨rfl, hx, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
      | head => exact h
      | tail _ h => exact nomatch h⟩
  have hn := NegPt.neg_proj g n hg hg1 hnf E x y (CRing.one KR) hP
  have h2' : evalK g (eqE E) [x.1, (NegPt.negY g n hg hg1 E x y (CRing.one KR)).1, kone g] = [] :=
    hn.2 (eqE E) (List.Mem.head _)
  have h3 : evalK g (eqE E) [(x3E g n hg hg1 E L x x).1, (y3E g n hg hg1 E L x y x).1, kone g] = [] :=
    pt.2 (eqE E) (List.Mem.head _)
  -- the chord through 2P and -P (the slope relation is trivial for equal points)
  have hl0 : CRing.mul KR L (CRing.add KR x (CRing.neg KR x)) = CRing.add KR y (CRing.neg KR y) := by lib_ring
  obtain ⟨_, mc2⟩ := chord_val g n hg hg1 hnf hone E (x3E g n hg hg1 E L x x) (y3E g n hg hg1 E L x y x) x
    (NegPt.negY g n hg hg1 E x y (CRing.one KR)) (lam2 g n hg hg1 E L) h3 h2' (hd2 L hL)
    (slope2 g n hg hg1 E x y x y L hl0)
  rw [x4_eq g n hg hg1 E x y x L] at mc2
  rw [y4_eq g n hg hg1 E x y x L] at mc2
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  exact MapsIn1.maps_in1 g n hg hg1 hnf (x3E g n hg hg1 E L x x) (y3E g n hg hg1 E L x y x) (CRing.one KR)
    W1 W2 W3 [x, NegPt.negY g n hg hg1 E x y (CRing.one KR), CRing.one KR] rfl pt.1.2.2 hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ mc2

end

end SubTan

#print axioms SubTan.TanEq
#print axioms SubTan.tan_val
#print axioms SubTan.sub_tan
