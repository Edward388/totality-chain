/-
  bsd/MapsPairP.lean — BSD goal T39F-E1c-4 -20 (the hypothesis hpair of bsd/MapsExP): for two affine points of
  E(K) the cover has a value that is a point of E(K), branch by branch as bsd/MapsPair:
    x1 /= x2           the value of L6 is proportional to the chord sum [x3 : y3 : 1] (bsd/Chord6.prop_chord), a
                       point (bsd/ChordPt.chord_pt); the cover sends the pair there (bsd/MapsProp.maps_of_prop)
    x1 = x2, y1 = y2, s /= 0   the same with the tangent sum (bsd/PropK9T.tan_prop, bsd/TanPt.tan_pt)
    x1 = x2, y1 = y2, s = 0    the value is O (bsd/DiscK.maps_tors'), a point (bsd/PtScale.pt_O)
    x1 = x2, y2 = -y1 - a1 x1 - a3   the value is O (bsd/MapsOpp.maps_opp)
    pair_chord, pair_tan, okP      the branches
    maps_pairP                     the statement
  Lean 4 core plus bsd/MapsPair, bsd/MapsProp, bsd/ChordAdd, bsd/TanPt, bsd/PropK9T. Proofs by hand.
-/
import bsd.MapsPair
import bsd.MapsProp
import bsd.ChordAdd
import bsd.TanPt
import bsd.PropK9T
import bsd.MapsScale

namespace MapsPairP
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **O is a point of E(K).** -/
theorem okP (hone : kone g ≠ []) (E : WCurve) : PtE g E (OK g) :=
  PtScale.pt_O g n hg hg1 E (CRing.one KR) hone

/-- **The chord branch.** -/
theorem pair_chord (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) :
    ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w := by
  obtain ⟨lam, hlK, hlam⟩ := LamEx.lam_chord g n hg hg1 hnf x1 y1 x2 y2 hd
  have hl : CRing.mul KR ⟨lam, hlK⟩ (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1) :=
    Subtype.ext hlam
  have pt := ChordPt.chord_pt g n hg hg1 hnf hone E x1 y1 x2 y2 ⟨lam, hlK⟩ h1 h2 hd hl
  have pr := Chord6.prop_chord g n hg hg1 hnf E x1 y1 x2 y2 ⟨lam, hlK⟩ h1 h2 hd hl
  exact ⟨_, pt, MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ _
    (MapsScale.val_K g n hg hg1 [x1, y1, CRing.one KR, x2, y2, CRing.one KR] _) pt.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [x1, y1, CRing.one KR, x2, y2, CRing.one KR] tup)
    (MapsChord.maps_chord g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 hd) pr pt.1.2.2⟩

/-- **The tangent branch.** -/
theorem pair_tan (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 ≠ []) :
    ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) (MapsDiag.dxs g x y) w := by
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
  exact ⟨_, pt, MapsProp.maps_of_prop g n hg hg1 hnf _ _ _ _
    (MapsScale.val_K g n hg hg1 [x, y, CRing.one KR, x, y, CRing.one KR] _) pt.1.2.1
    (fun tup _ => MapsScale.val_K g n hg hg1 [x, y, CRing.one KR, x, y, CRing.one KR] tup)
    (MapsDiag.maps_diag g n hg hg1 hnf hone E x y h hs) pr pt.1.2.2⟩

/-- **Every affine pair has a value of the cover that is a point of E(K).** -/
theorem maps_pairP (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = []) :
    ∃ w, PtE g E w ∧ MapsTo g (MapsAtO.cov E) ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val) w := by
  cases AffSplit.x_cases g n hg hg1 x1 x2 with
  | inr hx => exact pair_chord g n hg hg1 hnf hone E x1 y1 x2 y2 h1 h2 hx
  | inl ex =>
    rw [← ex] at h2 ⊢
    cases MapsPair.two_roots g n hg hg1 hnf E x1 y1 y2 h1 h2 with
    | inl ey =>
      rw [← ey]
      cases AffSplit.zero_cases g n hg hg1 (Diag9K.sK g n hg hg1 E x1 y1) with
      | inl hs =>
        exact ⟨_, okP g n hg hg1 hone E,
          DiscK.maps_tors' g n hg hg1 hnf hone E hd x1 y1 h1 (congrArg Subtype.val hs)⟩
      | inr hs =>
        exact pair_tan g n hg hg1 hnf hone E x1 y1 h1 hs
    | inr ho =>
      obtain ⟨ey, hs⟩ := ho
      rw [ey]
      exact ⟨_, okP g n hg hg1 hone E, MapsOpp.maps_opp g n hg hg1 hnf hone E x1 y1 h1 hs⟩

end

end MapsPairP

#print axioms MapsPairP.okP
#print axioms MapsPairP.pair_chord
#print axioms MapsPairP.pair_tan
#print axioms MapsPairP.maps_pairP
