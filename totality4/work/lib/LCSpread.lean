/-
  lib/LCSpread.lean — T46 shared library (G978–G979): spreading inequalities for positive log-concave sequences.

  In an ordered commutative ring (YMChain.ORing), for a with a_n > 0 and a_n a_{n+2} ≤ a_{n+1}²:
    mul_le_mul2     0 ≤ u ≤ v, 0 ≤ s ≤ t ⇒ us ≤ vt
    lc_spread       a_x a_{x+d+2} ≤ a_{x+1} a_{x+d+1}
    lc_inner        a_x a_{x+t+t+w} ≤ a_{x+t} a_{x+t+w}       (moving the two indices inward raises the product)
  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain
import lib.RingTac
import lib.Sum

namespace LibLCSpread
open DetChain LibRing YMChain

variable {R : Type} (K : CRing R) (O : ORing K)

theorem mul_le_mul2 (u v s t : R) (hu : O.le K.zero u) (huv : O.le u v) (hs : O.le K.zero s) (hst : O.le s t) :
    O.le (K.mul u s) (K.mul v t) := by
  have h1 : O.le (K.mul u s) (K.mul v s) := O.mul_le_mul_right _ _ _ huv hs
  have hv : O.le K.zero v := O.le_trans _ _ _ hu huv
  have h2 : O.le (K.mul s v) (K.mul t v) := O.mul_le_mul_right _ _ _ hst hv
  rw [K.mul_comm s v, K.mul_comm t v] at h2
  exact O.le_trans _ _ _ h1 h2

variable (a : Nat → R) (hpos : ∀ n, Pos K O (a n)) (hlc : ∀ n, O.le (K.mul (a n) (a (n + 2))) (K.mul (a (n + 1)) (a (n + 1))))

include hpos hlc in
theorem lc_spread (x : Nat) : ∀ d, O.le (K.mul (a x) (a (x + d + 2))) (K.mul (a (x + 1)) (a (x + d + 1)))
  | 0 => hlc x
  | d + 1 => by
    have ih := lc_spread x d
    have l := hlc (x + d + 1)
    have p1 : O.le K.zero (K.mul (a x) (a (x + d + 2))) := O.mul_nonneg _ _ (hpos _).1 (hpos _).1
    have p2 : O.le K.zero (K.mul (a (x + d + 1)) (a (x + d + 1 + 2))) := O.mul_nonneg _ _ (hpos _).1 (hpos _).1
    have hm := mul_le_mul2 K O _ _ _ _ p1 ih p2 l
    -- cancel c = a_{x+d+1} a_{x+d+2}
    have hc0 : O.le K.zero (K.mul (a (x + d + 1)) (a (x + d + 2))) := O.mul_nonneg _ _ (hpos _).1 (hpos _).1
    have hcne : K.mul (a (x + d + 1)) (a (x + d + 2)) ≠ K.zero := by
      intro h
      exact (hpos (x + d + 2)).2 (O.pos_mul_eq_zero _ _ (hpos _).1 (hpos _).2 h)
    apply O.pos_cancel _ _ _ hc0 hcne
    have e1 : K.mul (K.mul (a x) (a (x + (d + 1) + 2))) (K.mul (a (x + d + 1)) (a (x + d + 2)))
        = K.mul (K.mul (a x) (a (x + d + 2))) (K.mul (a (x + d + 1)) (a (x + d + 1 + 2))) := by
      rw [show x + (d + 1) + 2 = x + d + 1 + 2 by lib_nat]; lib_ring
    have e2 : K.mul (K.mul (a (x + 1)) (a (x + (d + 1) + 1))) (K.mul (a (x + d + 1)) (a (x + d + 2)))
        = K.mul (K.mul (a (x + 1)) (a (x + d + 1))) (K.mul (a (x + d + 1 + 1)) (a (x + d + 1 + 1))) := by
      rw [show x + (d + 1) + 1 = x + d + 2 by lib_nat, show x + d + 1 + 1 = x + d + 2 by lib_nat]; lib_ring
    rw [e1, e2]; exact hm

include hpos hlc in
theorem lc_inner (x : Nat) : ∀ t w, O.le (K.mul (a x) (a (x + t + t + w))) (K.mul (a (x + t)) (a (x + t + w)))
  | 0, w => by rw [show x + 0 + 0 + w = x + 0 + w by lib_nat]; exact O.le_refl _
  | t + 1, w => by
    have ih := lc_inner x t (w + 2)
    have st := lc_spread K O a hpos hlc (x + t) w
    rw [show x + t + t + (w + 2) = x + (t + 1) + (t + 1) + w by lib_nat, show x + t + (w + 2) = x + t + w + 2 by lib_nat] at ih
    rw [show x + (t + 1) = x + t + 1 by lib_nat, show x + t + 1 + w = x + t + w + 1 by lib_nat]
    exact O.le_trans _ _ _ ih st

end LibLCSpread

#print axioms LibLCSpread.mul_le_mul2
#print axioms LibLCSpread.lc_spread
#print axioms LibLCSpread.lc_inner
