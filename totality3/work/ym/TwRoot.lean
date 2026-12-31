/-
  ym/TwRoot — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 96): the overlaps along a path without exact roots.
  As ym/TwAngl, but the factors u need only 1 − δ ≤ u_x² V(x,x) ≤ 1; so the rationals are enough, where exact roots do not exist.
    ds'      |φ_x − φ_y|² = N(x,x) + N(y,y) − 2 N(x,y) for the vectors φ_x, which are now only nearly unit vectors
    dst      V(x,y)² ≥ (1 − d) V(x,x) V(y,y) gives |φ_x − φ_y|² ≤ 2 e, if 1 − e ≤ (1 − d)(1 − δ)²
    walk     |φ_{x_0} − φ_{x_{n+1}}|² ≤ 2 (n+1)² e
    ovl      **V(x_0,x_{n+1})² ≥ (1 − δ − (n+1)² e)² V(x_0,x_0) V(x_{n+1},x_{n+1})**, when the number in the bracket is at least 0
  The overlaps of neighbours stay a HYPOTHESIS.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDefc

namespace TwRoot

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwAngl (N Ps3 n0)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (V : A → A → R) (u : A → R)

/-- the square of the distance -/
def ds' (x y : A) : R := K.add (K.add (N K V u x x) (N K V u y y)) (K.neg (K.mul (tw K) (N K V u x y)))

variable (hp : Ps3 K O V) (δ : R) (hl : ∀ x, O.le (K.add K.one (K.neg δ)) (N K V u x x)) (hu : ∀ x, O.le (N K V u x x) K.one)
  (u0 : ∀ x, O.le K.zero (u x)) (V0 : ∀ x y, O.le K.zero (V x y))

include hp in
/-- positivity for the vectors -/
theorem ps (x y z : A) (a b c : R) : O.le K.zero (K.add (K.add (K.add (K.mul (K.mul a a) (N K V u x x)) (K.mul (K.mul b b) (N K V u y y))) (K.mul (K.mul c c) (N K V u z z)))
    (K.mul (tw K) (K.add (K.add (K.mul (K.mul a b) (N K V u x y)) (K.mul (K.mul b c) (N K V u y z))) (K.mul (K.mul a c) (N K V u x z))))) := by
  refine O.le_trans _ _ _ (hp x y z (K.mul a (u x)) (K.mul b (u y)) (K.mul c (u z))) (R2aAbs.leq K O _ _ ?_)
  unfold N
  generalize tw K = t
  lib_ring

include hp hu in
theorem le1 (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (x y : A) : O.le (N K V u x y) K.one := by
  have a := nn_add K O _ _ (nn_add K O _ _ (ps K O V u hp x y y K.one (K.neg K.one) K.zero) (to_sub K O _ _ (hu x))) (to_sub K O _ _ (hu y))
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 a) ?_
  generalize N K V u x y = n
  generalize N K V u y y = m
  generalize N K V u x x = l
  have e : K.mul half (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul K.one K.one) l) (K.mul (K.mul (K.neg K.one) (K.neg K.one)) m)) (K.mul (K.mul K.zero K.zero) m))
      (K.mul (tw K) (K.add (K.add (K.mul (K.mul K.one (K.neg K.one)) n) (K.mul (K.mul (K.neg K.one) K.zero) m)) (K.mul (K.mul K.one K.zero) n))))
      (K.add K.one (K.neg l))) (K.add K.one (K.neg m))) = K.mul (K.mul (tw K) half) (K.add K.one (K.neg n)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

include hp hl hu u0 V0 in
/-- **from the overlap to the distance** -/
theorem dst (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (d e : R) (d1 : O.le K.zero (K.add K.one (K.neg d)))
    (δ1 : O.le K.zero (K.add K.one (K.neg δ))) (he : O.le (K.add K.one (K.neg e)) (K.mul (K.add K.one (K.neg d)) (K.mul (K.add K.one (K.neg δ)) (K.add K.one (K.neg δ)))))
    (x y : A) (h : O.le (K.mul (K.add K.one (K.neg d)) (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y))) : O.le (ds' K V u x y) (K.mul (tw K) e) := by
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 x) (u0 x)) (O.mul_nonneg _ _ (u0 y) (u0 y))) (to_sub K O _ _ h)
  have b := O.mul_nonneg _ _ (n0 K O V u u0 V0 x y) (to_sub K O _ _ (le1 K O V u hp hu half h0 hh x y))
  have c := O.mul_nonneg _ _ d1 (to_sub K O _ _ (TwGroup.mul2 K O _ _ _ _ δ1 δ1 (hl x) (hl y)))
  have g := nn_add K O _ _ (nn_add K O _ _ a b) (nn_add K O _ _ c (to_sub K O _ _ he))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ g g) (nn_add K O _ _ (to_sub K O _ _ (hu x)) (to_sub K O _ _ (hu y)))) ?_
  unfold ds' N tw
  lib_ring

include hp in
/-- **three points** -/
theorem tri (x y z : A) (k : R) : O.le (K.mul k (ds' K V u x z)) (K.add (K.mul (K.add K.one k) (ds' K V u x y)) (K.mul (K.mul k (K.add K.one k)) (ds' K V u y z))) := by
  refine of_cert K O _ _ _ (ps K O V u hp x y z (K.neg K.one) (K.add K.one k) (K.neg k)) ?_
  unfold ds' tw
  generalize N K V u x y = a
  generalize N K V u y z = b
  generalize N K V u x z = c
  generalize N K V u x x = p
  generalize N K V u y y = q
  generalize N K V u z z = r
  lib_ring

include hp in
/-- **along a path** -/
theorem walk (h1 : O.le K.zero K.one) (p : Nat → A) (d : R) (r : Nat → R) (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one)
    (h : ∀ j, O.le (ds' K V u (p j) (p (j + 1))) (K.mul (tw K) d)) : ∀ n, O.le (ds' K V u (p 0) (p (n + 1))) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.mul (tw K) d))
  | 0 => by
    refine O.le_trans _ _ _ (h 0) (R2aAbs.leq K O _ _ ?_)
    show K.mul (tw K) d = K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) (K.mul (tw K) d)
    generalize tw K = t
    lib_ring
  | n + 1 => by
    have a := tri K O V u hp (p 0) (p (n + 1)) (p (n + 2)) (cN K (n + 1))
    have b := walk h1 p d r r0 hr h n
    have c := h (n + 1)
    have k0 := SU2CharExp.cN_nn K O h1 (n + 1)
    have k1 := nn_add K O _ _ h1 k0
    have t := nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a) (O.mul_nonneg _ _ k1 (to_sub K O _ _ b))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 k1) (to_sub K O _ _ c))
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (r0 n) t) ?_
    show K.add (K.mul (K.mul (K.add K.one (cN K (n + 1))) (K.add K.one (cN K (n + 1)))) (K.mul (tw K) d)) (K.neg (ds' K V u (p 0) (p (n + 2)))) = _
    have g := hr n
    revert g
    generalize cN K (n + 1) = k
    generalize ds' K V u (p 0) (p (n + 2)) = x
    generalize ds' K V u (p 0) (p (n + 1)) = y
    have w : ds' K V u (p (n + 1)) (p (n + 1 + 1)) = ds' K V u (p (n + 1)) (p (n + 2)) := rfl
    rw [w]
    generalize ds' K V u (p (n + 1)) (p (n + 2)) = z
    generalize r n = i
    generalize K.mul (tw K) d = e
    intro g
    have f : K.mul i (K.add (K.add (K.add (K.add (K.mul (K.add K.one k) y) (K.mul (K.mul k (K.add K.one k)) z)) (K.neg (K.mul k x))) (K.mul (K.add K.one k) (K.add (K.mul (K.mul k k) e) (K.neg y))))
        (K.mul (K.mul k (K.add K.one k)) (K.add e (K.neg z)))) = K.mul (K.mul i k) (K.add (K.mul (K.mul (K.add K.one k) (K.add K.one k)) e) (K.neg x)) := by lib_ring
    rw [f, g]
    lib_ring

include hp hl hu u0 V0 in
/-- **the overlap of distant points** -/
theorem ovl (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (p : Nat → A) (d e : R) (r : Nat → R)
    (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one) (d1 : O.le K.zero (K.add K.one (K.neg d))) (δ1 : O.le K.zero (K.add K.one (K.neg δ)))
    (he : O.le (K.add K.one (K.neg e)) (K.mul (K.add K.one (K.neg d)) (K.mul (K.add K.one (K.neg δ)) (K.add K.one (K.neg δ)))))
    (h : ∀ j, O.le (K.mul (K.add K.one (K.neg d)) (K.mul (V (p j) (p j)) (V (p (j + 1)) (p (j + 1))))) (K.mul (V (p j) (p (j + 1))) (V (p j) (p (j + 1))))) (n : Nat) (s : R)
    (hs : s = K.add (K.add K.one (K.neg δ)) (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) e))) (s0 : O.le K.zero s) :
    O.le (K.mul (K.mul s s) (K.mul (V (p 0) (p 0)) (V (p (n + 1)) (p (n + 1))))) (K.mul (V (p 0) (p (n + 1))) (V (p 0) (p (n + 1)))) := by
  have a := walk K O V u hp h1 p e r r0 hr (fun j => dst K O V u hp δ hl hu u0 V0 half h0 hh d e d1 δ1 he _ _ (h j)) n
  revert hs a
  generalize K.mul (cN K (n + 1)) (cN K (n + 1)) = m
  generalize p (n + 1) = y
  generalize p 0 = x
  intro hs a
  have b : O.le s (N K V u x y) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (nn_add K O _ _ (to_sub K O _ _ a) (nn_add K O _ _ (to_sub K O _ _ (hl x)) (to_sub K O _ _ (hl y))))) ?_
    rw [hs]
    unfold ds'
    generalize N K V u x y = z
    generalize N K V u x x = v
    generalize N K V u y y = w
    have g : K.mul half (K.add (K.add (K.mul m (K.mul (tw K) e)) (K.neg (K.add (K.add v w) (K.neg (K.mul (tw K) z)))))
        (K.add (K.add v (K.neg (K.add K.one (K.neg δ)))) (K.add w (K.neg (K.add K.one (K.neg δ)))))) =
        K.mul (K.mul (tw K) half) (K.add z (K.neg (K.add (K.add K.one (K.neg δ)) (K.neg (K.mul m e))))) := by
      unfold tw
      lib_ring
    rw [g, hh]
    lib_ring
  have c := O.mul_nonneg _ _ (O.mul_nonneg _ _ (V0 x x) (V0 y y)) (to_sub K O _ _ (TwGroup.mul2 K O _ _ _ _ s0 s0 b b))
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (V0 x y) (V0 x y))
    (to_sub K O _ _ (TwGroup.mul2 K O _ _ _ _ (n0 K O V u u0 V0 x x) (n0 K O V u u0 V0 y y) (hu x) (hu y)))
  refine of_cert K O _ _ _ (nn_add K O _ _ c q) ?_
  unfold N
  lib_ring

end TwRoot
#print axioms TwRoot.ps
#print axioms TwRoot.le1
#print axioms TwRoot.dst
#print axioms TwRoot.tri
#print axioms TwRoot.walk
#print axioms TwRoot.ovl
