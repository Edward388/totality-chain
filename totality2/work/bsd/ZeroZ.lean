/-
  bsd/ZeroZ.lean — BSD goal T39F-E1c-4 (the case Z = 0 from the curve equation): at [X : Y : 0] the Weierstrass
  cubic eqE (stmt/bsdf/Sha) evaluates to −X³, so a point of E(K) with Z = 0 has X³ = 0, hence X = 0
  (bsd/CubeZero), and it is O (bsd/PropO).
    eval_z0_g   the evaluation over any commutative ring
    z0_x        the statement in K
  Lean 4 core plus bsd/KInt, bsd/CubeZero. Proofs by hand.
-/
import bsd.KInt
import bsd.CubeZero

namespace ZeroZ
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval KInt

/-- **eqE at [X : Y : 0] is −X³** (over any commutative ring). -/
theorem eval_z0_g {R : Type} (K : CRing R) (ofI : Int → R) (E : WCurve) (X Y : R) :
    evalG K.add K.mul K.zero K.one ofI (eqE E) [X, Y, K.zero] = K.mul (ofI (-1)) (K.mul X (K.mul X X)) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (ofI (1)) (K.mul K.one (K.mul (K.mul (K.mul K.one Y) Y) (K.mul (K.mul K.one K.zero) K.one))))) (K.mul (ofI (E.a1)) (K.mul (K.mul K.one X) (K.mul (K.mul K.one Y) (K.mul (K.mul K.one K.zero) K.one))))) (K.mul (ofI (E.a3)) (K.mul K.one (K.mul (K.mul K.one Y) (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.one))))) (K.mul (ofI (-1)) (K.mul (K.mul (K.mul (K.mul K.one X) X) X) (K.mul K.one (K.mul K.one K.one))))) (K.mul (ofI (-E.a2)) (K.mul (K.mul (K.mul K.one X) X) (K.mul K.one (K.mul (K.mul K.one K.zero) K.one))))) (K.mul (ofI (-E.a4)) (K.mul (K.mul K.one X) (K.mul K.one (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.one))))) (K.mul (ofI (-E.a6)) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.zero) K.one))))) = _
  lib_ring

/-- **A point of E(K) with Z = 0 has X = 0.** -/
theorem z0_x (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (E : WCurve)
    (X Y : Kt g) (h : evalK g (eqE E) [X.1, Y.1, []] = []) : X.1 = [] := by
  have e := eval_val g n hg hg1 (eqE E) [X, Y, (kRing g n hg hg1).zero]
  rw [eval_z0_g (kRing g n hg hg1) (kofIntK g n hg hg1) E X Y] at e
  have e2 : (kRing g n hg hg1).mul (kofIntK g n hg hg1 (-1))
      (( kRing g n hg hg1).mul X ((kRing g n hg hg1).mul X X)) = (kRing g n hg hg1).zero := Subtype.ext (e.trans h)
  rw [kofIntK_neg g n hg hg1 1, kofIntK_one g n hg hg1] at e2
  apply CubeZero.cube_zero g n hg hg1 hnf X
  calc (kRing g n hg hg1).mul X ((kRing g n hg hg1).mul X X)
      = (kRing g n hg hg1).neg ((kRing g n hg hg1).mul ((kRing g n hg hg1).neg (kRing g n hg hg1).one)
          ((kRing g n hg hg1).mul X ((kRing g n hg hg1).mul X X))) := by lib_ring
    _ = (kRing g n hg hg1).neg (kRing g n hg hg1).zero := by rw [e2]
    _ = (kRing g n hg hg1).zero := by lib_ring

end ZeroZ

#print axioms ZeroZ.eval_z0_g
#print axioms ZeroZ.z0_x
