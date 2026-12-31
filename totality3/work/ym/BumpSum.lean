/-
  ym/BumpSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 7): the comparison of the Haar sum with a sum over
  coordinates by means of a bump.
  I is a weighted sum over points of A, J one over points of B, φ : B → A, and k x y ≥ 0 a function which is thought of as concentrated at x = φ y.
    c        I(x ↦ k x y) = c for every y: for the Haar sum and a k which depends on x (φ y)⁻¹ only, this is the invariance
    τ        f changes by a factor at most τ where k x y is not 0
    n0, n1   n0 f(x) ≤ f(x) J(k x) ≤ n1 f(x): the number of points of B near x, needed only where f does not vanish
    bu_up    **c J(f) ≤ τ n1 I(f)**
    bu_lo    **n0 I(f) ≤ τ c J(f)**
    nr_bu    so with the constant b, b τ n1 = c, in the weight of J, and n1 ≤ κ n0:  J(f) ≤ I(f) ≤ τ² κ J(f), the condition Nr of ym/MeasLoss
  Against ym/SumUniq the sum over the coordinates need not be nearly invariant under the group; it is enough to count its points near x.  The
  count and τ are assumptions here (Bu); they are not proved for a grid.
  Over every ordered commutative ring; nr_bu over the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.SumUniq

namespace BumpSum

open UVRec (to_sub of_cert nn_add)
open CubeMono (I I_cg I_c I_ad I_mo I_nn)
open SumUniq (I_sx I_w)

section
variable {R A B : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)
variable (w : A → R) (l : List A) (w' : B → R) (l' : List B) (φ : B → A) (k : A → B → R) (f : A → R) (c τ n0 n1 : R)

/-- the bump, the change of f on it, and the count of the points -/
structure Bu : Prop where
  iv : ∀ y, I K w l (fun x => k x y) = c
  up : ∀ x y, O.le (K.mul (k x y) (f (φ y))) (K.mul τ (K.mul (k x y) (f x)))
  lo : ∀ x y, O.le (K.mul (k x y) (f x)) (K.mul τ (K.mul (k x y) (f (φ y))))
  cu : ∀ x, O.le (K.mul (f x) (I K w' l' (k x))) (K.mul n1 (f x))
  cl : ∀ x, O.le (K.mul n0 (f x)) (K.mul (f x) (I K w' l' (k x)))

/-- the double sum -/
theorem db (h : Bu K O w l w' l' φ k f c τ n0 n1) :
    I K w l (fun x => I K w' l' (fun y => K.mul (k x y) (f (φ y)))) = K.mul c (I K w' l' (fun y => f (φ y))) := by
  rw [I_sx K w l w' (fun x y => K.mul (k x y) (f (φ y))) l', ← I_c]
  refine I_cg K _ _ _ _ (fun y => ?_)
  rw [I_cg K w l (fun x => K.mul (k x y) (f (φ y))) (fun x => K.mul (f (φ y)) (k x y)) (fun x => K.mul_comm _ _), I_c, h.iv y, K.mul_comm]

/-- f taken out of the inner sum -/
theorem ou (x : A) : I K w' l' (fun y => K.mul (k x y) (f x)) = K.mul (f x) (I K w' l' (k x)) :=
  (I_cg K w' l' _ (fun y => K.mul (f x) (k x y)) (fun _ => K.mul_comm _ _)).trans (I_c K w' l' (f x) (k x))

variable (w0 : ∀ z, O.le K.zero (w z)) (w0' : ∀ z, O.le K.zero (w' z)) (t0 : O.le K.zero τ)

theorem ml (a x y : R) (ha : O.le K.zero a) (h : O.le x y) : O.le (K.mul a x) (K.mul a y) :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ ha (to_sub K O _ _ h)) (by lib_ring)

include w0 w0' t0 in
/-- **from above** -/
theorem bu_up (h : Bu K O w l w' l' φ k f c τ n0 n1) : O.le (K.mul c (I K w' l' (fun y => f (φ y)))) (K.mul (K.mul τ n1) (I K w l f)) := by
  rw [← db K O w l w' l' φ k f c τ n0 n1 h, ← I_c]
  refine I_mo K O w l w0 _ _ (fun x => ?_)
  refine O.le_trans _ _ _ (I_mo K O w' l' w0' _ _ (h.up x)) ?_
  rw [I_c, ou, K.mul_assoc]
  exact ml K O _ _ _ t0 (h.cu x)

include w0 w0' in
/-- **from below** -/
theorem bu_lo (h : Bu K O w l w' l' φ k f c τ n0 n1) : O.le (K.mul n0 (I K w l f)) (K.mul (K.mul τ c) (I K w' l' (fun y => f (φ y)))) := by
  rw [K.mul_assoc, ← db K O w l w' l' φ k f c τ n0 n1 h, ← I_c, ← I_c]
  refine I_mo K O w l w0 _ _ (fun x => ?_)
  refine O.le_trans _ _ _ (h.cl x) ?_
  rw [← ou, ← I_c]
  exact I_mo K O w' l' w0' _ _ (h.lo x)
end

/-! ## the condition of ym/MeasLoss -/

open LibRat Open.YangMillsC.RatORing

/-- **the two sums agree up to τ² κ** -/
theorem nr_bu {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A) (k : A → B → Q) (f : A → Q) (c τ n0 n1 b κ : Q)
    (w0 : ∀ z, ratO.le ratR.zero (w z)) (w0' : ∀ z, ratO.le ratR.zero (w' z)) (f0 : ∀ x, ratO.le ratR.zero (f x)) (b0 : ratO.le ratR.zero b)
    (h : Bu ratR ratO w l w' l' φ k f c τ n0 n1) (t0 : YMChain.Pos ratR ratO τ) (p0 : YMChain.Pos ratR ratO n0) (p1 : YMChain.Pos ratR ratO n1)
    (e : ratR.mul b (ratR.mul τ n1) = c) (hk : ratO.le n1 (ratR.mul κ n0)) :
    MeasLoss.Nr w l (fun y => ratR.mul b (w' y)) l' φ (ratR.mul (ratR.mul τ τ) κ) f := by
  have a := bu_up ratR ratO w l w' l' φ k f c τ n0 n1 w0 w0' t0.1 h
  have d := bu_lo ratR ratO w l w' l' φ k f c τ n0 n1 w0 w0' h
  have j0 := I_nn ratR ratO w' l' w0' (fun y => f (φ y)) (fun y => f0 (φ y))
  unfold MeasLoss.Nr
  rw [I_w]
  rw [← e] at a d
  generalize I ratR w' l' (fun y => f (φ y)) = jf at a d j0 ⊢
  generalize I ratR w l f = i at a d ⊢
  constructor
  · refine B3Box.cancelN ratR ratO (ratR.mul τ n1) _ _ (B2Box.pos_mul ratR ratO _ _ t0 p1) ?_
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring)
  · refine B3Box.cancelN ratR ratO n0 _ _ p0 ?_
    refine ratO.le_trans _ _ _ d ?_
    have g := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0.1 t0.1) (ratO.mul_nonneg _ _ b0 j0)) (to_sub ratR ratO _ _ hk)
    exact of_cert ratR ratO _ _ _ g (by lib_ring)

end BumpSum
#print axioms BumpSum.db
#print axioms BumpSum.ou
#print axioms BumpSum.ml
#print axioms BumpSum.bu_up
#print axioms BumpSum.bu_lo
#print axioms BumpSum.nr_bu
