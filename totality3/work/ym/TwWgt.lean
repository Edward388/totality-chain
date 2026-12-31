/-
  ym/TwWgt — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 35): how much the weight 1/|x|^n of a mode changes
  under a shift of length at most one, and the balance of ym/TwOrb for the weight 1/|x|⁵.
  T² = |x|², S² = |x + y|², |y|² ≤ 1, T and S ≥ 0 with inverses.
    tri      **S ≤ T + 1**
    pw_lin   (1 + ε)^n ≤ 1 + t_n ε for 0 ≤ ε ≤ 1, t_n = 2^n − 1
    near     for w S^n = 1, w_0 T^n = 1, S ≤ (1 + ε) T, T ≤ (1 + ε) S: **|w − w_0| ≤ t_n ε w_0**
    shift    the same for a shift with ε T ≥ 2: so ε = 2/|x|
    orb5     **the balance over an orbit of shifted modes with the weights 1/|k + y|⁵ and η = 31 ε**, 2 ≤ ε |k|
  The number of modes in the shell |k| ≈ j is of the size j², the main term of an orbit of the size j⁻³ per mode and the errors of the size j⁻⁴; the sum
  over the shells is not made here.  The square |k + y|² stands for the mass of the mode, which it is for small phases only.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwOrb

namespace TwWgt

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (pw pw_nn mul2)
open TwOrb (Orb2)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **the triangle inequality for a short shift** -/
theorem tri (h1 : O.le K.zero K.one) (x y z y1 y2 y3 S T i : R) (hT : K.mul T T = sq3 K x y z) (hS : K.mul S S = sq3 K (K.add x y1) (K.add y y2) (K.add z y3))
    (hi : K.mul i T = K.one) (T0 : O.le K.zero T) (hy : O.le (sq3 K y1 y2 y3) K.one) : O.le S (K.add T K.one) := by
  refine TwLog.root K O S (K.add T K.one) h1 (of_cert K O _ _ _ T0 (by lib_ring)) ?_
  have n0 : O.le K.zero (sq3 K (K.add (K.mul i x) (K.neg y1)) (K.add (K.mul i y) (K.neg y2)) (K.add (K.mul i z) (K.neg y3))) :=
    nn_add K O _ _ (TwistGap.sq0 K O _) (nn_add K O _ _ (TwistGap.sq0 K O _) (TwistGap.sq0 K O _))
  have q := to_sub K O _ _ hy
  refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ T0 n0) (nn_add K O _ _ (O.mul_nonneg _ _ T0 q) q)) ?_
  have a : sq3 K (K.add (K.mul i x) (K.neg y1)) (K.add (K.mul i y) (K.neg y2)) (K.add (K.mul i z) (K.neg y3)) =
      K.add (K.add (K.mul (K.mul i i) (sq3 K x y z)) (K.neg (K.mul (K.mul (tw K) i) (K.add (K.mul x y1) (K.add (K.mul y y2) (K.mul z y3)))))) (sq3 K y1 y2 y3) := by
    unfold sq3 tw
    lib_ring
  have b : sq3 K (K.add x y1) (K.add y y2) (K.add z y3) = K.add (K.add (sq3 K x y z) (K.mul (tw K) (K.add (K.mul x y1) (K.add (K.mul y y2) (K.mul z y3))))) (sq3 K y1 y2 y3) := by
    unfold sq3 tw
    lib_ring
  rw [hS, a, b, ← hT]
  generalize K.add (K.mul x y1) (K.add (K.mul y y2) (K.mul z y3)) = u
  generalize sq3 K y1 y2 y3 = s
  have e : K.mul T (K.add (K.add (K.mul (K.mul i i) (K.mul T T)) (K.neg (K.mul (K.mul (tw K) i) u))) s) =
      K.add (K.add (K.mul (K.mul (K.mul i T) (K.mul i T)) T) (K.neg (K.mul (K.mul i T) (K.mul (tw K) u)))) (K.mul T s) := by
    generalize tw K = t
    lib_ring
  rw [e, hi]
  unfold tw
  lib_ring

/-- 2^n − 1 -/
def tn : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (K.add (tn n) (tn n)) K.one

theorem tn0 (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (tn K n)
  | 0 => O.le_refl _
  | n + 1 => nn_add K O _ _ (nn_add K O _ _ (tn0 h1 n) (tn0 h1 n)) h1

theorem pw_mono (h1 : O.le K.zero K.one) (a b : R) (a0 : O.le K.zero a) (h : O.le a b) : ∀ n, O.le (pw K a n) (pw K b n)
  | 0 => O.le_refl _
  | n + 1 => mul2 K O _ _ _ _ (pw_nn K O h1 a a0 n) a0 (pw_mono h1 a b a0 h n) h

theorem pw_ml (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_ml a b n]
    generalize pw K a n = u
    generalize pw K b n = v
    lib_ring

variable (ε : R) (e0 : O.le K.zero ε) (e1 : O.le ε K.one)

include e0 e1 in
theorem pw_lin (h1 : O.le K.zero K.one) : ∀ n, O.le (pw K (K.add K.one ε) n) (K.add K.one (K.mul (tn K n) ε))
  | 0 => R2aAbs.leq K O _ _ (by
      show K.one = K.add K.one (K.mul K.zero ε)
      lib_ring)
  | n + 1 => by
    have a := O.mul_nonneg _ _ (to_sub K O _ _ (pw_lin h1 n)) (nn_add K O _ _ h1 e0)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (tn0 K O h1 n) e0) (to_sub K O _ _ e1)
    refine of_cert K O _ _ _ (nn_add K O _ _ a b) ?_
    show K.add (K.add K.one (K.mul (K.add (K.add (tn K n) (tn K n)) K.one) ε)) (K.neg (K.mul (pw K (K.add K.one ε) n) (K.add K.one ε))) = _
    generalize pw K (K.add K.one ε) n = p
    generalize tn K n = t
    lib_ring

include e0 e1 in
theorem one_side (h1 : O.le K.zero K.one) (S T w w0 : R) (n : Nat) (T0 : O.le K.zero T) (S0 : O.le K.zero S) (a0 : O.le K.zero w) (b0 : O.le K.zero w0)
    (hw : K.mul w (pw K S n) = K.one) (hw0 : K.mul w0 (pw K T n) = K.one) (h : O.le T (K.mul (K.add K.one ε) S)) :
    O.le w (K.mul (K.add K.one (K.mul (tn K n) ε)) w0) := by
  have p := pw_mono K O h1 T _ T0 h n
  rw [pw_ml] at p
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ a0 b0) (to_sub K O _ _ p)
  have r := O.mul_nonneg _ _ b0 (to_sub K O _ _ (pw_lin K O ε e0 e1 h1 n))
  refine of_cert K O _ _ _ (nn_add K O _ _ q r) ?_
  revert hw hw0
  generalize pw K (K.add K.one ε) n = g
  generalize pw K S n = s
  generalize pw K T n = t
  generalize tn K n = c
  intro hw hw0
  have e : K.mul (K.mul w w0) (K.add (K.mul g s) (K.neg t)) = K.add (K.mul (K.mul w0 g) (K.mul w s)) (K.neg (K.mul w (K.mul w0 t))) := by lib_ring
  rw [e, hw, hw0]
  lib_ring

include e0 e1 in
/-- **the weight changes by a small part of itself** -/
theorem near (h1 : O.le K.zero K.one) (S T w w0 : R) (n : Nat) (T0 : O.le K.zero T) (S0 : O.le K.zero S) (a0 : O.le K.zero w) (b0 : O.le K.zero w0)
    (hw : K.mul w (pw K S n) = K.one) (hw0 : K.mul w0 (pw K T n) = K.one) (h : O.le T (K.mul (K.add K.one ε) S)) (g : O.le S (K.mul (K.add K.one ε) T)) :
    O.le (K.add w0 (K.neg (K.mul (K.mul (tn K n) ε) w0))) w ∧ O.le w (K.add w0 (K.mul (K.mul (tn K n) ε) w0)) := by
  have a := one_side K O ε e0 e1 h1 S T w w0 n T0 S0 a0 b0 hw hw0 h
  have b := one_side K O ε e0 e1 h1 T S w0 w n S0 T0 b0 a0 hw0 hw g
  have t0 := O.mul_nonneg _ _ (tn0 K O h1 n) e0
  refine ⟨?_, O.le_trans _ _ _ a (R2aAbs.leq K O _ _ (by
    generalize K.mul (tn K n) ε = u
    lib_ring))⟩
  revert b t0
  generalize K.mul (tn K n) ε = u
  intro b t0
  cases O.le_total w w0 with
  | inl c => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ b) (O.mul_nonneg _ _ t0 (to_sub K O _ _ c))) (by lib_ring)
  | inr c => exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ c) (O.mul_nonneg _ _ t0 b0)) (by lib_ring)

include e0 e1 in
/-- **a short shift** -/
theorem shift (h1 : O.le K.zero K.one) (x y z y1 y2 y3 S T w w0 : R) (n : Nat) (hT : K.mul T T = sq3 K x y z) (hS : K.mul S S = sq3 K (K.add x y1) (K.add y y2) (K.add z y3))
    (T0 : O.le K.zero T) (S0 : O.le K.zero S) (hy : O.le (sq3 K y1 y2 y3) K.one) (a0 : O.le K.zero w) (b0 : O.le K.zero w0)
    (hw : K.mul w (pw K S (n + 1)) = K.one) (hw0 : K.mul w0 (pw K T (n + 1)) = K.one) (big : O.le (tw K) (K.mul ε T)) :
    O.le (K.add w0 (K.neg (K.mul (K.mul (tn K (n + 1)) ε) w0))) w ∧ O.le w (K.add w0 (K.mul (K.mul (tn K (n + 1)) ε) w0)) := by
  have iv : ∀ v s : R, K.mul v (pw K s (n + 1)) = K.one → K.mul (K.mul v (pw K s n)) s = K.one := fun v s h => by
    rw [← h]
    show _ = K.mul v (K.mul (pw K s n) s)
    generalize pw K s n = p
    lib_ring
  have a := tri K O h1 x y z y1 y2 y3 S T _ hT hS (iv w0 T hw0) T0 hy
  have ny : sq3 K (K.neg y1) (K.neg y2) (K.neg y3) = sq3 K y1 y2 y3 := by
    unfold sq3
    lib_ring
  have bk : ∀ u v : R, K.add (K.add u v) (K.neg v) = u := fun u v => by lib_ring
  have b := tri K O h1 (K.add x y1) (K.add y y2) (K.add z y3) (K.neg y1) (K.neg y2) (K.neg y3) T S _ hS (by rw [bk, bk, bk]; exact hT) (iv w S hw) S0 (by rw [ny]; exact hy)
  refine near K O ε e0 e1 h1 S T w w0 (n + 1) T0 S0 a0 b0 hw hw0 ?_ ?_
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ b) (O.mul_nonneg _ _ e0 (to_sub K O _ _ b))) (nn_add K O _ _ (to_sub K O _ _ big) (to_sub K O _ _ e1))) ?_
    unfold tw
    lib_ring
  · refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (nn_add K O _ _ (to_sub K O _ _ big) h1)) ?_
    unfold tw
    lib_ring

include e0 e1 in
/-- **the balance with the weight 1/|k + y|⁵** -/
theorem orb5 (h1 : O.le K.zero K.one) (d1 d2 d3 α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (y1 y2 y3 x y z T w0 : R) (hy : O.le (sq3 K y1 y2 y3) K.one)
    (hT : K.mul T T = sq3 K x y z) (T0 : O.le K.zero T) (w00 : O.le K.zero w0) (hw0 : K.mul w0 (pw K T 5) = K.one) (big : O.le (tw K) (K.mul ε T))
    (S W : R → R → R → R) (hS : ∀ a b c, sq3 K a b c = sq3 K x y z → O.le K.zero (S a b c) ∧ K.mul (S a b c) (S a b c) = sq3 K (K.add a y1) (K.add b y2) (K.add c y3))
    (hW : ∀ a b c, sq3 K a b c = sq3 K x y z → O.le K.zero (W a b c) ∧ K.mul (W a b c) (pw K (S a b c) 5) = K.one) :
    O.le (K.mul (K.mul (fo K) w0) (K.add (K.mul (tw K) (K.mul (K.add (K.add α α) (K.neg β)) (K.mul (sq3 K x y z) (sq3 K d1 d2 d3))))
        (K.neg (K.mul (K.mul (tw K) (K.add K.one (tw K))) (K.add (K.mul β (K.mul (sq3 K y1 y2 y3) (sq3 K d1 d2 d3)))
          (K.mul (K.mul (K.mul (tn K 5) ε) (K.add α β)) (K.mul (K.add (sq3 K x y z) (sq3 K y1 y2 y3)) (sq3 K d1 d2 d3))))))))
      (Orb2 K (fun a b c => K.mul (W a b c) (nt K d1 d2 d3 α β (K.add a y1) (K.add b y2) (K.add c y3))) x y z) := by
  have q := fun a b c hs => shift K O ε e0 e1 h1 a b c y1 y2 y3 (S a b c) T (W a b c) w0 4 (hT.trans hs.symm) (hS a b c hs).2 T0 (hS a b c hs).1 hy (hW a b c hs).1 w00 (hW a b c hs).2 hw0 big
  exact TwOrb.orb K O d1 d2 d3 α β (K.mul (tn K 5) ε) w0 a0 b0 h1 w00 (O.mul_nonneg _ _ (O.mul_nonneg _ _ (tn0 K O h1 5) e0) w00) W y1 y2 y3 x y z
    (fun a b c hs => (q a b c hs).1) (fun a b c hs => (q a b c hs).2)

end TwWgt
#print axioms TwWgt.tri
#print axioms TwWgt.tn0
#print axioms TwWgt.pw_mono
#print axioms TwWgt.pw_ml
#print axioms TwWgt.pw_lin
#print axioms TwWgt.one_side
#print axioms TwWgt.near
#print axioms TwWgt.shift
#print axioms TwWgt.orb5
