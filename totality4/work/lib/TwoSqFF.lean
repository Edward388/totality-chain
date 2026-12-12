/-
  lib/TwoSqFF.lean — T46 shared library, cycle 257: number of solutions of a binary quadratic form (mod p).

  finite field data (LibFFSum), q − 1 = n + 1 = 2h, a, b ≠ 0, b·ib = 1:
    form_count   #{(x, y) : a x² + b y² = c} ≡ −(−a·ib)^h          (all c; for c ≠ 0 actually q − χ(−ab))
    two_squares  #{(x, y) : x² + y² = c} ≡ −(−1)^h
  (SqrtCountFF.sqrt_count + QuadSumFF.quad_sum.)
  Lean 4 core only, no axioms.
-/
import lib.QuadSumFF

namespace LibTwoSqFF
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

omit [DecidableEq R] in
theorem solve_y (a b c ib x y : R) (hib : K.mul b ib = K.one) :
    (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c) ↔ (K.mul y y = K.mul (sub K c (K.mul a (K.mul x x))) ib) := by
  constructor
  · intro e
    rw [← e]
    have : K.mul (sub K (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y))) (K.mul a (K.mul x x))) ib
        = K.mul (K.mul y y) (K.mul b ib) := by unfold sub; lib_ring
    rw [this, hib]; lib_ring
  · intro e
    have : K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y))
        = K.add c (K.mul (sub K c (K.mul a (K.mul x x))) (sub K (K.mul b ib) K.one)) := by
      rw [e]; unfold sub; lib_ring
    rw [this, hib]; unfold sub; lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **#{a x² + b y² = c} ≡ −(−a·ib)^h.** -/
theorem form_count (h : Nat) (hn : n + 1 = 2 * h) (a b c ib : R) (ha : a ≠ K.zero) (hib : K.mul b ib = K.one) :
    sum (toSemi K) (fun x => sum (toSemi K)
      (fun y => indK (toSemi K) (decide (K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c))) els) els
      = K.neg (pw K (K.mul (K.neg a) ib) h) := by
  have hib0 : ib ≠ K.zero := fun e => h10 (by rw [← hib, e]; lib_ring)
  rw [sum_ext (toSemi K) _ (fun x => sum (toSemi K)
      (fun y => indK (toSemi K) (decide (K.mul y y = K.mul (sub K c (K.mul a (K.mul x x))) ib))) els) (fun x =>
    sum_ext (toSemi K) _ _ (fun y => by
      by_cases e : K.add (K.mul a (K.mul x x)) (K.mul b (K.mul y y)) = c
      · rw [decide_eq_true e, decide_eq_true ((solve_y K a b c ib x y hib).1 e)]
      · rw [decide_eq_false e, decide_eq_false (fun e' => e ((solve_y K a b c ib x y hib).2 e'))]) els)]
  rw [sum_ext (toSemi K) _ _ (fun x => LibSqrtFF.sqrt_count K hK h10 els hd hall n hlen hfer hq h hn _), LibSqrtFF.sum_addK]
  rw [show sum (toSemi K) (fun _ => K.one) els = K.zero from powsum_zero_k K els n hlen hq]
  rw [sum_ext (toSemi K) _ (fun x => pw K (K.add (K.add (K.mul (K.mul (K.neg a) ib) (K.mul x x)) (K.mul K.zero x)) (K.mul c ib)) h)
    (fun x => by congr 1; unfold sub; lib_ring)]
  have ha' : K.mul (K.neg a) ib ≠ K.zero := fun e => by
    cases hK _ _ e with
    | inl e1 => exact ha (by have : a = K.neg (K.neg a) := by lib_ring
                             rw [this, e1]; lib_ring)
    | inr e2 => exact hib0 e2
  rw [LibQuadSumFF.quad_sum K hK h10 els hd hall n hlen hfer hq h hn _ _ _ ha']
  lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **#{x² + y² = c} ≡ −(−1)^h.** -/
theorem two_squares (h : Nat) (hn : n + 1 = 2 * h) (c : R) :
    sum (toSemi K) (fun x => sum (toSemi K)
      (fun y => indK (toSemi K) (decide (K.add (K.mul K.one (K.mul x x)) (K.mul K.one (K.mul y y)) = c))) els) els
      = K.neg (pw K (K.neg K.one) h) := by
  rw [form_count K hK h10 els hd hall n hlen hfer hq h hn K.one K.one c K.one h10 (by lib_ring),
    show K.mul (K.neg K.one) K.one = K.neg K.one by lib_ring]

end LibTwoSqFF

#print axioms LibTwoSqFF.solve_y
#print axioms LibTwoSqFF.form_count
#print axioms LibTwoSqFF.two_squares
