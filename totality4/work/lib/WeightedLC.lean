/-
  lib/WeightedLC.lean — T46 shared library (G1364): log-concavity relative to a log-concave weight implies log-concavity.

  Ordered commutative ring (YMChain.ORing). c_n > 0 with c_n c_(n+2) ≤ c_(n+1)², x arbitrary:
    weighted_lc     c_(n+1)² x_n x_(n+2) ≤ c_n c_(n+2) x_(n+1)²  ⇒  x_n x_(n+2) ≤ x_(n+1)²
    nb2_lc          (n+1)(n+3) Y_(n+1)² ≥ (n+2)² Y_n Y_(n+2)  ⇒  Y_n Y_(n+2) ≤ Y_(n+1)²     (Y_n/(n+1) log-concave ⇒ Y log-concave)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCHeat
import lib.PascalLC
import lib.LiggettULC1

namespace LibWeightedLC
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem weighted_lc (c0 c1 c2 x0 x1 x2 : R) (hc1 : Pos K O c1) (hc : O.le (K.mul c0 c2) (K.mul c1 c1))
    (h : O.le (K.mul (K.mul c1 c1) (K.mul x0 x2)) (K.mul (K.mul c0 c2) (K.mul x1 x1))) :
    O.le (K.mul x0 x2) (K.mul x1 x1) := by
  have sq := LibLiggettULC1.sq_nonneg' K O x1
  have m := O.mul_le_mul_right _ _ _ hc sq
  have t := O.le_trans _ _ _ h m
  have pc : O.le K.zero (K.mul c1 c1) := O.mul_nonneg _ _ hc1.1 hc1.1
  have nz : K.mul c1 c1 ≠ K.zero := fun e => hc1.2 (O.pos_mul_eq_zero _ _ hc1.1 hc1.2 e)
  apply O.pos_cancel _ _ _ pc nz
  exact congr_le K O (by lib_ring) (by lib_ring) t

/-- Y_n/(n+1) log-concave (division-free) ⇒ Y log-concave. -/
theorem nb2_lc (h10 : K.one ≠ K.zero) (Y : Nat → R) (n : Nat)
    (h : O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 2))) (K.mul (Y n) (Y (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 3))) (K.mul (Y (n + 1)) (Y (n + 1))))) :
    O.le (K.mul (Y n) (Y (n + 2))) (K.mul (Y (n + 1)) (Y (n + 1))) := by
  apply weighted_lc K O (castN K (n + 1)) (castN K (n + 2)) (castN K (n + 3)) _ _ _ (LibLCHeat.castN_succ_pos K O h10 (n + 1))
  · have l := LibLCHeat.lc_succ K O n
    exact l
  · exact h

end LibWeightedLC

#print axioms LibWeightedLC.weighted_lc
#print axioms LibWeightedLC.nb2_lc
