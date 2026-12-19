/-
  bsd/ChordPt.lean — T39F-E1c-4 (the value of the chord branch is a point of E(K)): for affine points
  P1 = (x1, y1), P2 = (x2, y2) of E(K), x1 /= x2, slope lam with lam (x2 - x1) = y2 - y1, the chord sum
      [x3 : y3 : 1],  x3 = lam^2 + a1 lam - a2 - x1 - x2,  y3 = -(lam + a1) x3 - (y1 - lam x1) - a3,
  in the form of bsd/Chord6.prop_chord, is a point of E(K). The y3 of Chord6 is ChordOn.y3c (a ring identity),
  so bsd/ChordOnK.chord_on_k applies; [x : y : 1] on E is a point (bsd/PtScale.pt_scaled with d = 1).
    y3_eq        the two forms of y3 agree (over any commutative ring)
    pt_aff       [x : y : 1] with eqE = 0 is a point of E(K)
    chord_pt     the statement
  Lean 4 core plus bsd/ChordOnK, bsd/PtScale. Proofs by hand.
-/
import bsd.ChordOnK
import bsd.PtScale

namespace ChordPt
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  KIExpr

/-- **The y3 of bsd/Chord6 is ChordOn.y3c.** -/
theorem y3_eq {R : Type} (K : CRing R) (a1 a3 l x1 y1 t : R) :
    K.add (K.add (K.neg (K.mul (K.add l a1) t)) (K.neg (K.add y1 (K.neg (K.mul l x1))))) (K.neg a3)
      = ChordOn.y3c K a1 a3 l x1 y1 t := by
  show _ = K.add (K.add (K.neg (K.add (K.mul l (K.add t (K.neg x1))) y1)) (K.neg (K.mul a1 t))) (K.neg a3)
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **[x : y : 1] with eqE = 0 is a point of E(K).** -/
theorem pt_aff (hone : kone g ≠ []) (E : WCurve) (x y : Kt g) (h : evalK g (eqE E) [x.1, y.1, kone g] = []) :
    PtE g E [x.1, y.1, kone g] := by
  have p := PtScale.pt_scaled g n hg hg1 E x y (CRing.one KR) h hone
  have ex : CRing.mul KR (CRing.one KR) x = x := by lib_ring
  have ey : CRing.mul KR (CRing.one KR) y = y := by lib_ring
  have e1 : CRing.mul KR (CRing.one KR) (CRing.one KR) = CRing.one KR := by lib_ring
  rw [ex, ey, e1] at p
  exact p

/-- **The chord sum is a point of E(K).** -/
theorem chord_pt (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (x1 y1 x2 y2 lam : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hd : x1.1 ≠ x2.1) (hl : CRing.mul KR lam (CRing.add KR x2 (CRing.neg KR x1)) = CRing.add KR y2 (CRing.neg KR y1)) :
    PtE g E [(CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR lam lam) (CRing.mul KR (kofIntK g n hg hg1 E.a1) lam)) (CRing.neg KR (kofIntK g n hg hg1 E.a2))) (CRing.neg KR x1)) (CRing.neg KR x2)).1, (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR lam (kofIntK g n hg hg1 E.a1)) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR lam lam) (CRing.mul KR (kofIntK g n hg hg1 E.a1) lam)) (CRing.neg KR (kofIntK g n hg hg1 E.a2))) (CRing.neg KR x1)) (CRing.neg KR x2)))) (CRing.neg KR (CRing.add KR y1 (CRing.neg KR (CRing.mul KR lam x1))))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g] := by
  rw [y3_eq KR]
  exact pt_aff g n hg hg1 hone E _ _ (ChordOnK.chord_on_k g n hg hg1 hnf E x1 y1 x2 y2 lam h1 h2 hd hl)

end

end ChordPt

#print axioms ChordPt.y3_eq
#print axioms ChordPt.pt_aff
#print axioms ChordPt.chord_pt
