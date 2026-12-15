/-
  ym/HaarPt — T45C-CL1-G-e step (e3a): pointwise left and right invariance of a Haar integral at a group point.
  HaarOK.left/right state invariance modulo the equations of G on a second symbolic matrix Y.  At a rational point
  τ where Y satisfies the equations of G (every generator of G.at Y vanishes), the ideal term vanishes, and the
  first-link partial integral at τ is h of the specialised polynomial (HaarGenP.ev_partHG).  So
      h( p(X Y) with Y := τ ) = h(p)   and   h( p(Y X) with Y := τ ) = h(p)
  for every polynomial p in the first matrix.  With p = f(X V X*) at a fixed V this is the invariance of the
  conjugation average under V -> Y V Y* (step e3 of the completeness route).
    eq_of_qsub   a - b = 0 -> a = b
    right_pt     h(specH tau (p(X Y))) = h(p)
    left_pt      h(specH tau (p(Y X))) = h(p)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenP

namespace HaarPt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP

theorem eq_of_qsub (a b : Q) (e : qsub a b = zeroQ) : a = b := by
  have h1 : a = ratR.add (qsub a b) b := by
    show a = ratR.add (ratR.add a (ratR.neg b)) b
    lib_ring
  rw [e] at h1
  rw [h1]
  show ratR.add ratR.zero b = b
  lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **right invariance at a group point** -/
theorem right_pt (p : MP) (hp : OnlyX G.N p) (τ : Nat → Q)
    (hY : ∀ g, g ∈ G.at (2 * G.N * G.N) → evP τ g = zeroQ) :
    h (specH G.N τ (atM G.N (cmMul G.N (cmVar G.N 0) (cmVar G.N (2 * G.N * G.N))) p)) = h p := by
  have e := InId_ev _ τ hY _ (hh.right p hp)
  rw [evP_sub, ev_partHG G h hh, evP_C] at e
  exact eq_of_qsub _ _ e

include hh in
/-- **left invariance at a group point** -/
theorem left_pt (p : MP) (hp : OnlyX G.N p) (τ : Nat → Q)
    (hY : ∀ g, g ∈ G.at (2 * G.N * G.N) → evP τ g = zeroQ) :
    h (specH G.N τ (atM G.N (cmMul G.N (cmVar G.N (2 * G.N * G.N)) (cmVar G.N 0)) p)) = h p := by
  have e := InId_ev _ τ hY _ (hh.left p hp)
  rw [evP_sub, ev_partHG G h hh, evP_C] at e
  exact eq_of_qsub _ _ e

end

end HaarPt

#print axioms HaarPt.eq_of_qsub
#print axioms HaarPt.right_pt
#print axioms HaarPt.left_pt
