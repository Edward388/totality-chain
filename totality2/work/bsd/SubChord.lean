/-
  bsd/SubChord.lean — BSD goal T39F-E1e-6 (the subtraction identity in the chord case, affine representatives):
  for affine points P = (x1, y1), Q = (x2, y2) with x1 != x2, the chord sum S = P + Q = (x3, y3) (slope lam) and, when
  x3 != x2, the chord through S and -Q = (x2, -y2 - a1 x2 - a3) has slope lam' = -lam - a1 and gives back
  (x4, y4) = (x1, y1); all three facts are ring identities in K (no division, no curve equation; the a2_subc
  computation found the symbolic identity). So any value w of the cover at (P, Q) satisfies
  (w, -Q) -> P (bsd/MapsChord, bsd/Chord6.prop_chord, bsd/MapsIn1).
    x3E, y3E     the chord sum
    slope2       the second slope
    x4_eq, y4_eq the second chord gives back P
    chord_val    the cover's value at two affine points with x1 != x2
    sub_chord    the statement
  Lean 4 core plus bsd/MapsPairP, bsd/SubO. Proofs by hand.
-/
import bsd.MapsPairP
import bsd.SubO

namespace SubChord
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- x3 = lam^2 + a1 lam - a2 - x1 - x2. -/
def x3E (E : WCurve) (lam x1 x2 : Kt g) : Kt g :=
  CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR lam lam) (CRing.mul KR (kofIntK g n hg hg1 E.a1) lam))
    (CRing.neg KR (kofIntK g n hg hg1 E.a2))) (CRing.neg KR x1)) (CRing.neg KR x2)

/-- y3 = -(lam + a1) x3 - (y1 - lam x1) - a3. -/
def y3E (E : WCurve) (lam x1 y1 x2 : Kt g) : Kt g :=
  CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR lam (kofIntK g n hg hg1 E.a1))
    (x3E g n hg hg1 E lam x1 x2))) (CRing.neg KR (CRing.add KR y1 (CRing.neg KR (CRing.mul KR lam x1)))))
    (CRing.neg KR (kofIntK g n hg hg1 E.a3))

/-- The second slope. -/
def lam2 (E : WCurve) (lam : Kt g) : Kt g := CRing.neg KR (CRing.add KR lam (kofIntK g n hg hg1 E.a1))

theorem slope2 (E : WCurve) (x1 y1 x2 y2 lam : Kt g)
    (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1)) :
    CRing.mul KR (lam2 g n hg hg1 E lam) (CRing.add KR x2 (CRing.neg KR (x3E g n hg hg1 E lam x1 x2)))
      = CRing.add KR (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (CRing.neg KR (y3E g n hg hg1 E lam x1 y1 x2)) := by
  unfold lam2 y3E NegPt.negY
  generalize x3E g n hg hg1 E lam x1 x2 = x3
  calc _ = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.neg KR y2)
            (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)))
            (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR))))
          (CRing.neg KR (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR lam
            (kofIntK g n hg hg1 E.a1)) x3)) (CRing.neg KR (CRing.add KR y1 (CRing.neg KR (CRing.mul KR lam x1)))))
            (CRing.neg KR (kofIntK g n hg hg1 E.a3)))))
          (CRing.add KR (CRing.add KR y2 (CRing.neg KR y1))
            (CRing.neg KR (CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1))))) := by lib_ring
    _ = _ := by rw [hl]; lib_ring

theorem x4_eq (E : WCurve) (x1 _y1 x2 lam : Kt g) :
    x3E g n hg hg1 E (lam2 g n hg hg1 E lam) (x3E g n hg hg1 E lam x1 x2) x2 = x1 := by
  unfold x3E lam2
  lib_ring

theorem y4_eq (E : WCurve) (x1 y1 x2 lam : Kt g) :
    y3E g n hg hg1 E (lam2 g n hg hg1 E lam) (x3E g n hg hg1 E lam x1 x2) (y3E g n hg hg1 E lam x1 y1 x2) x2 = y1 := by
  unfold y3E
  rw [x4_eq g n hg hg1 E x1 y1 x2 lam]
  unfold x3E lam2
  lib_ring

include hg hg1 in
/-- **The cover's value at two affine points with x1 != x2 is the chord sum.** -/
theorem chord_val (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 lam : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1)) :
    PtE g E [(x3E g n hg hg1 E lam x1 x2).1, (y3E g n hg hg1 E lam x1 y1 x2).1, kone g] ∧
    MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)
      [(x3E g n hg hg1 E lam x1 x2).1, (y3E g n hg hg1 E lam x1 y1 x2).1, kone g] := by
  have pt := ChordPt.chord_pt g n hg hg1 hnf hone E x1 y1 x2 y2 lam h1 h2 hd hl
  have pr := Chord6.prop_chord g n hg hg1 hnf E x1 y1 x2 y2 lam h1 h2 hd hl
  exact ⟨pt, MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ _
    (MapsScale.val_K g n hg hg1 [x1, y1, CRing.one KR, x2, y2, CRing.one KR] _) pt.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [x1, y1, CRing.one KR, x2, y2, CRing.one KR] tup)
    (MapsChord.maps_chord g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 hd) pr pt.1.2.2⟩

include hg hg1 in
/-- **(P + Q) + (-Q) = P in the chord case (affine representatives, x1 != x2, x3 != x2).** -/
theorem sub_chord (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 lam : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1))
    (hd2 : (x3E g n hg hg1 E lam x1 x2).1 ≠ x2.1) (w : List QP) (hw : PtE g E w)
    (hm : MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w) :
    MapsTo g (MapsAtO.cov E) (w ++ [x2.1, (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)).1, kone g])
      [x1.1, y1.1, kone g] := by
  obtain ⟨pt, mc⟩ := chord_val g n hg hg1 hnf hone E x1 y1 x2 y2 lam h1 h2 hd hl
  have hx := TrivUnit.kelt3 g _ _ _ x1.2 y1.2 (CRing.one KR).2
  have hx2 := TrivUnit.kelt3 g _ _ _ x2.2 y2.2 (CRing.one KR).2
  have pw : PropK g w [(x3E g n hg hg1 E lam x1 x2).1, (y3E g n hg hg1 E lam x1 y1 x2).1, kone g] :=
    MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w _ (TrivSub.kelt_app g _ _ hx hx2) hw.1.2.1 pt.1.2.1 hm mc
  -- -Q is a point
  have hP2 : PtE g E [x2.1, y2.1, (CRing.one KR).1] := ⟨⟨rfl, hx2, ⟨kone g, List.Mem.tail _ (List.Mem.tail _
    (List.Mem.head _)), hone⟩⟩, fun e he => by cases he with
      | head => exact h2
      | tail _ h => exact nomatch h⟩
  have hn := NegPt.neg_proj g n hg hg1 hnf E x2 y2 (CRing.one KR) hP2
  have h2' : evalK g (eqE E) [x2.1, (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)).1, kone g] = [] :=
    hn.2 (eqE E) (List.Mem.head _)
  have h3 : evalK g (eqE E) [(x3E g n hg hg1 E lam x1 x2).1, (y3E g n hg hg1 E lam x1 y1 x2).1, kone g] = [] :=
    pt.2 (eqE E) (List.Mem.head _)
  -- the second chord
  obtain ⟨_, mc2⟩ := chord_val g n hg hg1 hnf hone E (x3E g n hg hg1 E lam x1 x2) (y3E g n hg hg1 E lam x1 y1 x2) x2
    (NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR)) (lam2 g n hg hg1 E lam) h3 h2' hd2
    (slope2 g n hg hg1 E x1 y1 x2 y2 lam hl)
  rw [x4_eq g n hg hg1 E x1 y1 x2 lam] at mc2
  rw [y4_eq g n hg hg1 E x1 y1 x2 lam] at mc2
  -- move the first slot to w
  obtain ⟨W1, W2, W3, ew⟩ := TrivSub.kt3 g E w hw
  subst ew
  exact MapsIn1.maps_in1 g n hg hg1 hnf (x3E g n hg hg1 E lam x1 x2) (y3E g n hg hg1 E lam x1 y1 x2) (CRing.one KR)
    W1 W2 W3 [x2, NegPt.negY g n hg hg1 E x2 y2 (CRing.one KR), CRing.one KR] rfl pt.1.2.2 hw.1.2.2
    (PropScale.prop_symm g n hg hg1 _ _ pw) (MapsAtO.cov E) (CovDeg.cov_deg E) _ mc2

end

end SubChord

#print axioms SubChord.x3E
#print axioms SubChord.y3E
#print axioms SubChord.lam2
#print axioms SubChord.slope2
#print axioms SubChord.x4_eq
#print axioms SubChord.y4_eq
#print axioms SubChord.chord_val
#print axioms SubChord.sub_chord
