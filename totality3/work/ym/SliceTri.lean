/-
  ym/SliceTri — T45, CL1-b3 (Band0, step 47m-9b2, route d, part 95): the kernel of 2(n+1) steps of a symmetric kernel of a time slice is positive on every
  three points.
    form     for M = a K(x, .) + b K(y, .) + c K(w, .), K = K_(n+1), the integral of M² is the quadratic form of K_(2(n+1)) at x, y, w
    ps3      **K_(2(n+1)) as a kernel on the configurations of a slice satisfies ym/TwAngl.Ps3**
    walk     so the distances of ym/TwAngl add along a path for this kernel, once the overlaps of neighbours are given and roots u with u² K(x,x) = 1
  The two by two minors are in ym/SliceDbl.minor.  The numbers u are square roots and exist in the rationals only in special cases; for the use on the box
  the statement has to be carried to the reals, which is not done here.  A fixed truncation of the action.  Lean 4 core only, no axioms.
-/
import ym.GramCorr
import ym.TwHalf
import ym.GaussPos

namespace SliceTri

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)

/-- the configurations of a slice -/
def Pt (S : Nat) : Type := { x : Cf // x.length = S ∧ UC x }

/-- a polynomial kernel on them -/
def Kr (S : Nat) (A : MP) (x y : Pt S) : Q := evC SU2.N A (cat [x.1, y.1])

theorem em (F H : MP) (z : Cf) : evC SU2.N (mpMul F H) z = ratR.mul (evC SU2.N F z) (evC SU2.N H z) := evC_mul SU2 F H z

/-- **the integral of the square** -/
theorem form (S : Nat) (A B C : MP) (a b c : Q) : integN SU2 haarSU2 S (mpMul (lin ratR.one c (lin a b A B) C) (lin ratR.one c (lin a b A B) C)) =
    ratR.add (ratR.add (ratR.add (ratR.mul (ratR.mul a a) (integN SU2 haarSU2 S (mpMul A A))) (ratR.mul (ratR.mul b b) (integN SU2 haarSU2 S (mpMul B B))))
      (ratR.mul (ratR.mul c c) (integN SU2 haarSU2 S (mpMul C C))))
      (ratR.mul (GaussLoss.tw ratR) (ratR.add (ratR.add (ratR.mul (ratR.mul a b) (integN SU2 haarSU2 S (mpMul A B))) (ratR.mul (ratR.mul b c) (integN SU2 haarSU2 S (mpMul B C))))
        (ratR.mul (ratR.mul a c) (integN SU2 haarSU2 S (mpMul A C))))) := by
  refine (int_eq S _ (lin ratR.one ratR.one (lin ratR.one (ratR.mul c c) (lin (ratR.mul a a) (ratR.mul b b) (mpMul A A) (mpMul B B)) (mpMul C C))
    (lin (GaussLoss.tw ratR) (ratR.mul (GaussLoss.tw ratR) (ratR.mul a c)) (lin (ratR.mul a b) (ratR.mul b c) (mpMul A B) (mpMul B C)) (mpMul A C))) (fun z _ _ => ?_)).trans ?_
  · rw [em, ev_lin, ev_lin, ev_lin, ev_lin, ev_lin, ev_lin, ev_lin, em, em, em, em, em, em]
    generalize evC SU2.N A z = p
    generalize evC SU2.N B z = q
    generalize evC SU2.N C z = r
    unfold GaussLoss.tw
    lib_ring
  · rw [GramCorr.int_l, GramCorr.int_l, GramCorr.int_l, GramCorr.int_l, GramCorr.int_l]
    generalize GaussLoss.tw ratR = t
    lib_ring

/-- **positive on three points** -/
theorem ps3 (S : Nat) (V : MP) (hV : Sy S V) (n : Nat) : TwAngl.Ps3 ratR ratO (Kr S (kp S V (n + n + 1))) := fun x y w a b c => by
  have g : ∀ x y : Pt S, Kr S (kp S V (n + n + 1)) x y = integN SU2 haarSU2 S (mpMul (SliceDbl.rw1 S (kp S V n) x.1) (SliceDbl.rw1 S (kp S V n) y.1)) :=
    fun x y => SliceDbl.gram S V hV n x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2
  rw [g x x, g y y, g w w, g x y, g y w, g x w, ← form]
  exact IntCS.int_sq S _

/-- **distances add along a path** -/
theorem walk (S : Nat) (V : MP) (hV : Sy S V) (m : Nat) (u : Pt S → Q) (hu : ∀ x, ratR.mul (ratR.mul (u x) (u x)) (Kr S (kp S V (m + m + 1)) x x) = ratR.one)
    (p : Nat → Pt S) (d : Q) (r : Nat → Q) (r0 : ∀ k, ratO.le ratR.zero (r k)) (hr : ∀ k, ratR.mul (r k) (SU2Char.cN ratR (k + 1)) = ratR.one)
    (h : ∀ j, ratO.le (TwAngl.ds ratR (Kr S (kp S V (m + m + 1))) u (p j) (p (j + 1))) (ratR.mul (GaussLoss.tw ratR) d)) (n : Nat) :
    ratO.le (TwAngl.ds ratR (Kr S (kp S V (m + m + 1))) u (p 0) (p (n + 1)))
      (ratR.mul (ratR.mul (SU2Char.cN ratR (n + 1)) (SU2Char.cN ratR (n + 1))) (ratR.mul (GaussLoss.tw ratR) d)) :=
  TwAngl.walk ratR ratO _ u (ps3 S V hV m) hu (GaussPos.one_nn ratR ratO) p d r r0 hr h n

end SliceTri
#print axioms SliceTri.em
#print axioms SliceTri.form
#print axioms SliceTri.ps3
#print axioms SliceTri.walk
