/-
  ym/PolyCut — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7a): a polynomial which cuts like an indicator.
  For 0 ≤ u ≤ 1 let q(u) = 1 − (1 − u^M)^M'.  With u = 1 − E/E₀ for an energy 0 ≤ E ≤ E₀:
    bern     1 − n (1 − u) ≤ u^n
    q_nn, q_le1   0 ≤ q ≤ 1
    q_low    **1 − q ≤ (M (1 − u))^M'**: q is close to 1 where the energy is small, M E/E₀ < 1
    q_up     **q ≤ M' u^M**: q is small where u^M is small, that is where the energy is large
  The sums over the configurations of a slice are invariant for polynomials only (ym/PolyInv), so the indicator of ym/SliceCut cannot be
  moved; q of the plaquette energy is a polynomial.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.PlaqMove
import ym.SU2CharExp

namespace PolyCut

open YMChain UVRec
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the powers -/
def pw (a : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul a (pw a n)

section
variable (h1 : O.le K.zero K.one)
include h1

theorem pw_nn (a : R) (a0 : O.le K.zero a) : ∀ n, O.le K.zero (pw K a n)
  | 0 => h1
  | n + 1 => O.mul_nonneg _ _ a0 (pw_nn a a0 n)

theorem pw_le1 (a : R) (a0 : O.le K.zero a) (a1 : O.le a K.one) : ∀ n, O.le (pw K a n) K.one
  | 0 => O.le_refl _
  | n + 1 => by
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ a0 (to_sub K O _ _ (pw_le1 a a0 a1 n))) (to_sub K O _ _ a1)) ?_
    show K.add K.one (K.neg (K.mul a (pw K a n))) = _
    generalize pw K a n = p
    lib_ring

theorem pw_mo (a b : R) (a0 : O.le K.zero a) (ab : O.le a b) : ∀ n, O.le (pw K a n) (pw K b n)
  | 0 => O.le_refl _
  | n + 1 => PlaqMove.mul_sq K O _ _ _ _ a0 (pw_nn K O h1 b (O.le_trans _ _ _ a0 ab) n) ab (pw_mo a b a0 ab n)

/-- **Bernoulli** -/
theorem bern (u : R) (u0 : O.le K.zero u) : ∀ n, O.le (K.add K.one (K.neg (K.mul (cN K n) (K.add K.one (K.neg u))))) (pw K u n)
  | 0 => by
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    show K.add K.one (K.neg (K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg u)))))) = K.zero
    lib_ring
  | n + 1 => by
    have ih := bern u u0 n
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ u0 (to_sub K O _ _ ih))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (TwistGap.sq0 K O (K.add K.one (K.neg u))))) ?_
    show K.add (K.mul u (pw K u n)) (K.neg (K.add K.one (K.neg (K.mul (K.add K.one (cN K n)) (K.add K.one (K.neg u)))))) = _
    generalize pw K u n = p
    generalize cN K n = c
    lib_ring
end

/-- the cut -/
def q (u : R) (M M' : Nat) : R := K.add K.one (K.neg (pw K (K.add K.one (K.neg (pw K u M))) M'))

section
variable (h1 : O.le K.zero K.one) (u : R) (u0 : O.le K.zero u) (u1 : O.le u K.one) (M M' : Nat)
include h1 u0 u1

theorem v_nn : O.le K.zero (K.add K.one (K.neg (pw K u M))) := to_sub K O _ _ (pw_le1 K O h1 u u0 u1 M)
theorem v_le1 : O.le (K.add K.one (K.neg (pw K u M))) K.one := by
  refine of_cert K O _ _ _ (pw_nn K O h1 u u0 M) ?_
  generalize pw K u M = p
  lib_ring

theorem q_nn : O.le K.zero (q K u M M') := to_sub K O _ _ (pw_le1 K O h1 _ (v_nn K O h1 u u0 u1 M) (v_le1 K O h1 u u0 u1 M) M')

theorem q_le1 : O.le (q K u M M') K.one := by
  refine of_cert K O _ _ _ (pw_nn K O h1 _ (v_nn K O h1 u u0 u1 M) M') ?_
  show K.add K.one (K.neg (K.add K.one (K.neg (pw K (K.add K.one (K.neg (pw K u M))) M')))) = _
  generalize pw K (K.add K.one (K.neg (pw K u M))) M' = p
  lib_ring

/-- **the cut is close to 1 at small energies** -/
theorem q_low : O.le (K.add K.one (K.neg (q K u M M'))) (pw K (K.mul (cN K M) (K.add K.one (K.neg u))) M') := by
  have hv : O.le (K.add K.one (K.neg (pw K u M))) (K.mul (cN K M) (K.add K.one (K.neg u))) := by
    refine of_cert K O _ _ _ (to_sub K O _ _ (bern K O h1 u u0 M)) ?_
    generalize pw K u M = p
    generalize K.mul (cN K M) (K.add K.one (K.neg u)) = c
    lib_ring
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.le_refl K.zero) ?_) (pw_mo K O h1 _ _ (v_nn K O h1 u u0 u1 M) hv M')
  show K.add (pw K (K.add K.one (K.neg (pw K u M))) M') (K.neg (K.add K.one (K.neg (K.add K.one (K.neg (pw K (K.add K.one (K.neg (pw K u M))) M')))))) = K.zero
  generalize pw K (K.add K.one (K.neg (pw K u M))) M' = p
  lib_ring

/-- **the cut is small at large energies** -/
theorem q_up : O.le (q K u M M') (K.mul (cN K M') (pw K u M)) := by
  have b := bern K O h1 (K.add K.one (K.neg (pw K u M))) (v_nn K O h1 u u0 u1 M) M'
  refine of_cert K O _ _ _ (to_sub K O _ _ b) ?_
  show K.add (K.mul (cN K M') (pw K u M)) (K.neg (K.add K.one (K.neg (pw K (K.add K.one (K.neg (pw K u M))) M')))) = _
  generalize pw K (K.add K.one (K.neg (pw K u M))) M' = A
  generalize pw K u M = B
  generalize cN K M' = c
  lib_ring
end

end PolyCut

#print axioms PolyCut.bern
#print axioms PolyCut.q_nn
#print axioms PolyCut.q_le1
#print axioms PolyCut.q_low
#print axioms PolyCut.q_up
