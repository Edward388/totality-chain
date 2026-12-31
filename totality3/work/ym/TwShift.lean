/-
  ym/TwShift — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 58): a small constant added at every site of the
  chain of ym/TwMode2.stp.
  x is the barrier with the terms D_n, y the one with a constant κ ≥ 0: y_{n+1} = h_n² y_n + κ.
    add      x + y is the barrier for D_n + κ
    nn       y ≥ 0
    tel      Σ_{i<n} (1 − h_i²) y_i + y_n = y_0 + n κ
    sum      **Σ_{i<n} y_i ≤ r (y_0 + n κ)** when r (1 − h_i²) ≥ 1
    prod     **Π (G_i + x_i + y_i) ≤ Π (G_i + x_i) E(Σ y_i)** when G_i + x_i ≥ 1
  So the cost of the phases, κ = 10 ζ in ym/TwPhase, adds at most 10 ζ r per step to the logarithm, r a bound of 1/(1 − h²), of the size of the inverse
  chord.  HYPOTHESIS: a function E with the rules of the exponential function.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPhase

namespace TwShift

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwLog (Hr)
open TwGroup (mul2)
open TwTwo (Pi Pi_nn)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h x y D : Nat → R) (κ : R)

theorem add (hx : ∀ n, x (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (x n)) (D n)) (hy : ∀ n, y (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (y n)) κ) (n : Nat) :
    K.add (x (n + 1)) (y (n + 1)) = K.add (K.mul (K.mul (h n) (h n)) (K.add (x n) (y n))) (K.add (D n) κ) := by
  rw [hx, hy]
  lib_ring

variable (hy : ∀ n, y (n + 1) = K.add (K.mul (K.mul (h n) (h n)) (y n)) κ) (y0 : O.le K.zero (y 0)) (k0 : O.le K.zero κ)

include hy y0 k0 in
theorem nn : ∀ n, O.le K.zero (y n)
  | 0 => y0
  | n + 1 => by
    rw [hy]
    exact nn_add K O _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (h n)) (nn n)) k0

include hy in
theorem tel : ∀ n, K.add (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n) (y n) = K.add (y 0) (K.mul (cN K n) κ)
  | 0 => by
    show K.add K.zero (y 0) = K.add (y 0) (K.mul K.zero κ)
    lib_ring
  | n + 1 => by
    have q := tel n
    show K.add (K.add (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (y n))) (y (n + 1)) =
      K.add (y 0) (K.mul (K.add K.one (cN K n)) κ)
    have e : K.add (y 0) (K.mul (K.add K.one (cN K n)) κ) = K.add (K.add (y 0) (K.mul (cN K n) κ)) κ := by
      generalize cN K n = m
      lib_ring
    rw [e, ← q, hy]
    generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n = s
    lib_ring

include hy y0 k0 in
/-- **the sum of the shifts** -/
theorem sum (r : R) (r0 : O.le K.zero r) (hr : ∀ n, O.le K.one (K.mul r (K.add K.one (K.neg (K.mul (h n) (h n)))))) (n : Nat) :
    O.le (Hr K y n) (K.mul r (K.add (y 0) (K.mul (cN K n) κ))) := by
  have a : ∀ n, O.le (Hr K y n) (K.mul r (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n)) := fun n => by
    induction n with
    | zero => exact R2aAbs.leq K O _ _ (by
        show K.zero = K.mul r K.zero
        lib_ring)
    | succ n ih =>
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ ih) (O.mul_nonneg _ _ (nn K O h y κ hy y0 k0 n) (to_sub K O _ _ (hr n)))) ?_
      show K.add (K.mul r (K.add (Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n) (K.mul (K.add K.one (K.neg (K.mul (h n) (h n)))) (y n))))
        (K.neg (K.add (Hr K y n) (y n))) = _
      generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n = s
      generalize Hr K y n = s'
      lib_ring
  refine O.le_trans _ _ _ (a n) ?_
  rw [← tel K h y κ hy n]
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ r0 (nn K O h y κ hy y0 k0 n)) ?_
  generalize Hr K (fun i => K.mul (K.add K.one (K.neg (K.mul (h i) (h i)))) (y i)) n = s
  lib_ring

/-- **the shifts leave the product** -/
theorem prod (h1 : O.le K.zero K.one) (E : R → R) (Ea : ∀ a b, E (K.add a b) = K.mul (E a) (E b)) (E0 : E K.zero = K.one) (E1 : ∀ a, O.le (K.add K.one a) (E a)) (En : ∀ a, O.le K.zero (E a))
    (G : Nat → R) (yn : ∀ n, O.le K.zero (y n)) (g1 : ∀ n, O.le K.one (K.add (G n) (x n))) :
    ∀ n, O.le (Pi K (fun i => K.add (G i) (K.add (x i) (y i))) n) (K.mul (Pi K (fun i => K.add (G i) (x i)) n) (E (Hr K y n)))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.one = K.mul K.one (E K.zero)
      rw [E0]
      lib_ring)
  | n + 1 => by
    have g0 : ∀ n, O.le K.zero (K.add (G n) (x n)) := fun n => O.le_trans _ _ _ h1 (g1 n)
    have g2 : ∀ n, O.le K.zero (K.add (G n) (K.add (x n) (y n))) := fun n => of_cert K O _ _ _ (nn_add K O _ _ (g0 n) (yn n)) (by lib_ring)
    have q := prod h1 E Ea E0 E1 En G yn g1 n
    have s : O.le (K.add (G n) (K.add (x n) (y n))) (K.mul (K.add (G n) (x n)) (E (y n))) := by
      refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (g0 n) (to_sub K O _ _ (E1 (y n)))) (O.mul_nonneg _ _ (yn n) (to_sub K O _ _ (g1 n)))) ?_
      generalize E (y n) = z
      lib_ring
    refine O.le_trans _ _ _ (mul2 K O _ _ _ _ (g2 n) (Pi_nn K O h1 _ g2 n) s q) (R2aAbs.leq K O _ _ ?_)
    show _ = K.mul (K.mul (K.add (G n) (x n)) (Pi K (fun i => K.add (G i) (x i)) n)) (E (K.add (Hr K y n) (y n)))
    rw [Ea]
    generalize Pi K (fun i => K.add (G i) (x i)) n = p
    generalize E (y n) = z
    generalize E (Hr K y n) = z'
    lib_ring

end TwShift
#print axioms TwShift.add
#print axioms TwShift.nn
#print axioms TwShift.tel
#print axioms TwShift.sum
#print axioms TwShift.prod
