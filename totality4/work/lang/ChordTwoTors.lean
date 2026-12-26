/-
  lang/ChordTwoTors — LGL Shimura step, piece E10 (points of order two in the group law of lang/ChordGroup). Over field
  data, for an affine point P = (x, y):
      2y = 0  ⇒  P + P = O,   2y = 0  ⇒  −P = P                                       (dbl_zero, neg_self)
      P + P = O  ⇒  2y = 0                                                              (two_tors)
  so the affine points of order two are exactly those with 2y = 0.
    isO, dbl_zero, neg_self, two_tors
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace ChordTwoTors

open DetChain LibRing ChordThird ChordPoint ChordRat ChordNeg TangentThird TangentPoint ChordGroup

/-- whether a point is the point at infinity. -/
def isO {R : Type} : Pt R → Bool
  | Pt.O => true
  | Pt.A _ _ => false

section
variable {R : Type} (K : CRing R)

theorem dbl_zero (F : FD K) (a2 a4 x y : R) (hy : K.add y y = K.zero) :
    padd K F a2 a4 (Pt.A x y) (Pt.A x y) = Pt.O := by
  have hx := isz_of_zero K F (K.add x (K.neg x)) (by lib_ring)
  have h2 := isz_of_zero K F (K.add y y) hy
  show addA K F a2 a4 x y x y = Pt.O
  unfold addA
  rw [hx, h2]

theorem neg_self (x y : R) (hy : K.add y y = K.zero) : pneg K (Pt.A x y) = Pt.A x y := by
  have e : K.neg y = y := by
    have k : K.neg y = K.add y (K.neg (K.add y y)) := by lib_ring
    rw [k, hy]
    lib_ring
  show Pt.A x (K.neg y) = Pt.A x y
  rw [e]

theorem two_tors (F : FD K) (a2 a4 x y : R) (h : padd K F a2 a4 (Pt.A x y) (Pt.A x y) = Pt.O) :
    K.add y y = K.zero := by
  have hx := isz_of_zero K F (K.add x (K.neg x)) (by lib_ring)
  cases hb : F.isz (K.add y y) with
  | true => exact F.hz _ hb
  | false =>
    have h' : addA K F a2 a4 x y x y = Pt.O := h
    unfold addA at h'
    rw [hx, hb] at h'
    unfold tanP at h'
    have k : false = true := congrArg (isO (R := R)) h'
    have hf : False := Bool.noConfusion k
    exact hf.elim

end

end ChordTwoTors

#print axioms ChordTwoTors.isO
#print axioms ChordTwoTors.dbl_zero
#print axioms ChordTwoTors.neg_self
#print axioms ChordTwoTors.two_tors
