/-
  ym/TwAngl — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 91): the overlaps of a positive kernel along a path.
  V is a symmetric kernel, positive on every three points, V ≥ 0, with u_x² V(x,x) = 1, u ≥ 0; N(x,y) = u_x u_y V(x,y), so V(x,y) is the product of two
  vectors and N that of the unit vectors.
    le1      N(x,y) ≤ 1
    dst      V(x,y)² ≥ (1 − d) V(x,x) V(y,y) gives 2 − 2 N(x,y) ≤ 2 d
    tri      k |φ_z − φ_x|² ≤ (k + 1) |φ_y − φ_x|² + k (k + 1) |φ_z − φ_y|²
    walk     **if this holds with one d for neighbours on a path x_0, x_1, ..., then 2 − 2 N(x_0, x_n) ≤ 2 n² d**
    ovl      **and V(x_0,x_n)² ≥ (1 − n² d)² V(x_0,x_0) V(x_n,x_n) when n² d ≤ 1**
  So the overlap of the kernel at two points, the condition of ym/CellLoss, follows from the overlaps of neighbours only.  No comparison of the diagonal
  values at different points is needed; the factor Λ of ym/TwRoad.cell is avoided.  The overlap of neighbours with n² d bounded for all boxes is a
  HYPOTHESIS here and OPEN.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwRoad
import ym.SU2CharExp

namespace TwAngl

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A : Type} (V : A → A → R) (u : A → R)

/-- the normalised kernel -/
def N (x y : A) : R := K.mul (K.mul (u x) (u y)) (V x y)
/-- the square of the distance of the unit vectors -/
def ds (x y : A) : R := K.mul (tw K) (K.add K.one (K.neg (N K V u x y)))
/-- positive on three points -/
def Ps3 : Prop := ∀ (x y z : A) (a b c : R), O.le K.zero (K.add (K.add (K.add (K.mul (K.mul a a) (V x x)) (K.mul (K.mul b b) (V y y))) (K.mul (K.mul c c) (V z z)))
  (K.mul (tw K) (K.add (K.add (K.mul (K.mul a b) (V x y)) (K.mul (K.mul b c) (V y z))) (K.mul (K.mul a c) (V x z)))))

variable (hp : Ps3 K O V) (hu : ∀ x, K.mul (K.mul (u x) (u x)) (V x x) = K.one) (u0 : ∀ x, O.le K.zero (u x)) (V0 : ∀ x y, O.le K.zero (V x y))

include hp hu in
/-- positivity for the unit vectors -/
theorem ps (x y z : A) (a b c : R) : O.le K.zero (K.add (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c))
    (K.mul (tw K) (K.add (K.add (K.mul (K.mul a b) (N K V u x y)) (K.mul (K.mul b c) (N K V u y z))) (K.mul (K.mul a c) (N K V u x z))))) := by
  refine O.le_trans _ _ _ (hp x y z (K.mul a (u x)) (K.mul b (u y)) (K.mul c (u z))) (R2aAbs.leq K O _ _ ?_)
  have e : ∀ (a : R) (x : A), K.mul (K.mul (K.mul a (u x)) (K.mul a (u x))) (V x x) = K.mul a a := fun a x => by
    have f : K.mul (K.mul (K.mul a (u x)) (K.mul a (u x))) (V x x) = K.mul (K.mul a a) (K.mul (K.mul (u x) (u x)) (V x x)) := by lib_ring
    rw [f, hu]
    lib_ring
  rw [e, e, e]
  unfold N
  generalize tw K = t
  lib_ring

include u0 V0 in
theorem n0 (x y : A) : O.le K.zero (N K V u x y) := O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 x) (u0 y)) (V0 x y)

include hp hu in
theorem le1 (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (x y : A) : O.le (N K V u x y) K.one := by
  have a := O.mul_nonneg _ _ h0 (ps K O V u hp hu x y y K.one (K.neg K.one) K.zero)
  refine of_cert K O _ _ _ a ?_
  generalize N K V u x y = n
  generalize N K V u y y = m
  have e : K.mul half (K.add (K.add (K.add (K.mul K.one K.one) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul K.zero K.zero))
      (K.mul (tw K) (K.add (K.add (K.mul (K.mul K.one (K.neg K.one)) n) (K.mul (K.mul (K.neg K.one) K.zero) m)) (K.mul (K.mul K.one K.zero) n)))) =
      K.mul (K.mul (tw K) half) (K.add K.one (K.neg n)) := by
    unfold tw
    lib_ring
  rw [e, hh]
  lib_ring

include hp hu u0 V0 in
/-- **from the overlap to the distance** -/
theorem dst (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (x y : A) (d : R)
    (h : O.le (K.mul (K.add K.one (K.neg d)) (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y))) : O.le (ds K V u x y) (K.mul (tw K) d) := by
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (u0 x) (u0 x)) (O.mul_nonneg _ _ (u0 y) (u0 y))) (to_sub K O _ _ h)
  have e : K.mul (K.mul (K.mul (u x) (u x)) (K.mul (u y) (u y))) (K.add (K.mul (V x y) (V x y)) (K.neg (K.mul (K.add K.one (K.neg d)) (K.mul (V x x) (V y y))))) =
      K.add (K.mul (N K V u x y) (N K V u x y)) (K.neg (K.mul (K.add K.one (K.neg d)) (K.mul (K.mul (K.mul (u x) (u x)) (V x x)) (K.mul (K.mul (u y) (u y)) (V y y))))) := by
    unfold N
    lib_ring
  rw [e, hu, hu] at a
  have b := O.mul_nonneg _ _ (n0 K O V u u0 V0 x y) (to_sub K O _ _ (le1 K O V u hp hu h1 half h0 hh x y))
  have c := nn_add K O _ _ a b
  refine of_cert K O _ _ _ (nn_add K O _ _ c c) ?_
  unfold ds tw
  generalize N K V u x y = n
  lib_ring

include hp hu in
/-- **three points** -/
theorem tri (x y z : A) (k : R) : O.le (K.mul k (ds K V u x z)) (K.add (K.mul (K.add K.one k) (ds K V u x y)) (K.mul (K.mul k (K.add K.one k)) (ds K V u y z))) := by
  refine of_cert K O _ _ _ (ps K O V u hp hu x y z (K.neg K.one) (K.add K.one k) (K.neg k)) ?_
  unfold ds tw
  generalize N K V u x y = a
  generalize N K V u y z = b
  generalize N K V u x z = c
  lib_ring

include hp hu in
/-- **along a path** -/
theorem walk (h1 : O.le K.zero K.one) (p : Nat → A) (d : R) (r : Nat → R) (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one)
    (h : ∀ j, O.le (ds K V u (p j) (p (j + 1))) (K.mul (tw K) d)) : ∀ n, O.le (ds K V u (p 0) (p (n + 1))) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.mul (tw K) d))
  | 0 => by
    refine O.le_trans _ _ _ (h 0) (R2aAbs.leq K O _ _ ?_)
    show K.mul (tw K) d = K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) (K.mul (tw K) d)
    generalize tw K = t
    lib_ring
  | n + 1 => by
    have a := tri K O V u hp hu (p 0) (p (n + 1)) (p (n + 2)) (cN K (n + 1))
    have b := walk h1 p d r r0 hr h n
    have c := h (n + 1)
    have k0 := SU2CharExp.cN_nn K O h1 (n + 1)
    have k1 := nn_add K O _ _ h1 k0
    have t := nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ a) (O.mul_nonneg _ _ k1 (to_sub K O _ _ b))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 k1) (to_sub K O _ _ c))
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ (r0 n) t) ?_
    show K.add (K.mul (K.mul (K.add K.one (cN K (n + 1))) (K.add K.one (cN K (n + 1)))) (K.mul (tw K) d)) (K.neg (ds K V u (p 0) (p (n + 2)))) = _
    have g := hr n
    revert g
    generalize cN K (n + 1) = k
    generalize ds K V u (p 0) (p (n + 2)) = x
    generalize ds K V u (p 0) (p (n + 1)) = y
    have w : ds K V u (p (n + 1)) (p (n + 1 + 1)) = ds K V u (p (n + 1)) (p (n + 2)) := rfl
    rw [w]
    generalize ds K V u (p (n + 1)) (p (n + 2)) = z
    generalize r n = i
    generalize K.mul (tw K) d = e
    intro g
    have f : K.mul i (K.add (K.add (K.add (K.add (K.mul (K.add K.one k) y) (K.mul (K.mul k (K.add K.one k)) z)) (K.neg (K.mul k x))) (K.mul (K.add K.one k) (K.add (K.mul (K.mul k k) e) (K.neg y))))
        (K.mul (K.mul k (K.add K.one k)) (K.add e (K.neg z)))) = K.mul (K.mul i k) (K.add (K.mul (K.mul (K.add K.one k) (K.add K.one k)) e) (K.neg x)) := by lib_ring
    rw [f, g]
    lib_ring

include hp hu u0 V0 in
/-- **the overlap of distant points** -/
theorem ovl (h1 : O.le K.zero K.one) (half : R) (h0 : O.le K.zero half) (hh : K.mul (tw K) half = K.one) (p : Nat → A) (d : R) (r : Nat → R)
    (r0 : ∀ k, O.le K.zero (r k)) (hr : ∀ k, K.mul (r k) (cN K (k + 1)) = K.one)
    (h : ∀ j, O.le (K.mul (K.add K.one (K.neg d)) (K.mul (V (p j) (p j)) (V (p (j + 1)) (p (j + 1))))) (K.mul (V (p j) (p (j + 1))) (V (p j) (p (j + 1))))) (n : Nat)
    (hd : O.le (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d) K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d))) (K.add K.one (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) d))))
        (K.mul (V (p 0) (p 0)) (V (p (n + 1)) (p (n + 1))))) (K.mul (V (p 0) (p (n + 1))) (V (p 0) (p (n + 1)))) := by
  have a := walk K O V u hp hu h1 p d r r0 hr (fun j => dst K O V u hp hu u0 V0 h1 half h0 hh _ _ d (h j)) n
  revert hd a
  generalize K.mul (cN K (n + 1)) (cN K (n + 1)) = m
  generalize p (n + 1) = y
  generalize p 0 = x
  intro hd a
  have b : O.le (K.add K.one (K.neg (K.mul m d))) (N K V u x y) := by
    refine of_cert K O _ _ _ (O.mul_nonneg _ _ h0 (to_sub K O _ _ a)) ?_
    unfold ds
    generalize N K V u x y = z
    have e : K.mul half (K.add (K.mul m (K.mul (tw K) d)) (K.neg (K.mul (tw K) (K.add K.one (K.neg z))))) = K.mul (K.mul (tw K) half) (K.add (K.mul m d) (K.neg (K.add K.one (K.neg z)))) := by
      generalize tw K = t
      lib_ring
    rw [e, hh]
    lib_ring
  have c := TwGroup.mul2 K O _ _ _ _ (to_sub K O _ _ hd) (to_sub K O _ _ hd) b b
  have q := O.mul_nonneg _ _ (O.mul_nonneg _ _ (V0 x x) (V0 y y)) (to_sub K O _ _ c)
  refine of_cert K O _ _ _ q ?_
  have e : K.mul (K.mul (V x x) (V y y)) (K.mul (N K V u x y) (N K V u x y)) = K.mul (K.mul (K.mul (K.mul (u x) (u x)) (V x x)) (K.mul (K.mul (u y) (u y)) (V y y))) (K.mul (V x y) (V x y)) := by
    unfold N
    lib_ring
  rw [hu, hu] at e
  generalize K.add K.one (K.neg (K.mul m d)) = s
  have f : K.mul (K.mul (V x x) (V y y)) (K.add (K.mul (N K V u x y) (N K V u x y)) (K.neg (K.mul s s))) =
      K.add (K.mul (K.mul (V x x) (V y y)) (K.mul (N K V u x y) (N K V u x y))) (K.neg (K.mul (K.mul s s) (K.mul (V x x) (V y y)))) := by lib_ring
  rw [f, e]
  lib_ring

end TwAngl
#print axioms TwAngl.ps
#print axioms TwAngl.n0
#print axioms TwAngl.le1
#print axioms TwAngl.dst
#print axioms TwAngl.tri
#print axioms TwAngl.walk
#print axioms TwAngl.ovl
