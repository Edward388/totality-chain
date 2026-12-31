/-
  ym/BumpErr — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 8): ym/BumpSum with an error.
  The Haar sum is exact for polynomials only, so the bump k is a polynomial and does not vanish far from its centre.  The conditions of
  ym/BumpSum are therefore asked up to d k + e in each term and up to e' in the count of the points, which is at most m.
    be_up    **c J(f) ≤ τ n1 I(f) + (τ e' + e J(1) + d m) I(1)**
    be_lo    **n0 I(f) ≤ τ c J(f) + (e' + e J(1) + d m) I(1)**
    nr_be    when both errors are at most the part δ of the main term, and (1 + δ) n1 ≤ κ (1 − δ) n0, J with the constant b, b (1 + δ) τ n1 = c, has
             J(f) ≤ I(f) ≤ τ² κ J(f)
  The conditions (Be) are assumptions here; they are not proved for a grid.
  Over every ordered commutative ring; nr_be over the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BumpSum

namespace BumpErr

open UVRec (to_sub of_cert nn_add)
open CubeMono (I I_cg I_c I_ad I_mo I_nn)
open SumUniq (I_sx I_w)
open BumpSum (ml ou)

section
variable {R A B : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)
variable (w : A → R) (l : List A) (w' : B → R) (l' : List B) (φ : B → A) (k : A → B → R) (f : A → R) (c τ n0 n1 e e' d m : R)

/-- the conditions with errors -/
structure Be : Prop where
  iv : ∀ y, I K w l (fun x => k x y) = c
  up : ∀ x y, O.le (K.mul (k x y) (f (φ y))) (K.add (K.add (K.mul τ (K.mul (k x y) (f x))) (K.mul d (k x y))) (K.mul e K.one))
  lo : ∀ x y, O.le (K.mul (k x y) (f x)) (K.add (K.add (K.mul τ (K.mul (k x y) (f (φ y)))) (K.mul d (k x y))) (K.mul e K.one))
  cu : ∀ x, O.le (K.mul (f x) (I K w' l' (k x))) (K.add (K.mul n1 (f x)) (K.mul e' K.one))
  cl : ∀ x, O.le (K.mul n0 (f x)) (K.add (K.mul (f x) (I K w' l' (k x))) (K.mul e' K.one))
  mm : ∀ x, O.le (I K w' l' (k x)) m

theorem db (h : Be K O w l w' l' φ k f c τ n0 n1 e e' d m) :
    I K w l (fun x => I K w' l' (fun y => K.mul (k x y) (f (φ y)))) = K.mul c (I K w' l' (fun y => f (φ y))) := by
  rw [I_sx K w l w' (fun x y => K.mul (k x y) (f (φ y))) l', ← I_c]
  refine I_cg K _ _ _ _ (fun y => ?_)
  rw [I_cg K w l (fun x => K.mul (k x y) (f (φ y))) (fun x => K.mul (f (φ y)) (k x y)) (fun x => K.mul_comm _ _), I_c, h.iv y, K.mul_comm]

variable (w0 : ∀ z, O.le K.zero (w z)) (w0' : ∀ z, O.le K.zero (w' z)) (t0 : O.le K.zero τ) (dn : O.le K.zero d)

include w0 w0' t0 dn in
/-- **from above** -/
theorem be_up (h : Be K O w l w' l' φ k f c τ n0 n1 e e' d m) : O.le (K.mul c (I K w' l' (fun y => f (φ y))))
    (K.add (K.mul (K.mul τ n1) (I K w l f)) (K.mul (K.add (K.add (K.mul τ e') (K.mul e (I K w' l' (fun _ => K.one)))) (K.mul d m)) (I K w l (fun _ => K.one)))) := by
  rw [← db K O w l w' l' φ k f c τ n0 n1 e e' d m h, ← I_c, ← I_c, ← I_ad]
  refine I_mo K O w l w0 _ _ (fun x => ?_)
  refine O.le_trans _ _ _ (I_mo K O w' l' w0' _ _ (h.up x)) ?_
  rw [I_ad, I_ad, I_c, I_c, I_c, ou]
  have a := ml K O _ _ _ t0 (h.cu x)
  have q := ml K O _ _ _ dn (h.mm x)
  generalize I K w' l' (fun _ => K.one) = j
  generalize I K w' l' (k x) = s at a q ⊢
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ q)) (by lib_ring)

include w0 w0' dn in
/-- **from below** -/
theorem be_lo (h : Be K O w l w' l' φ k f c τ n0 n1 e e' d m) : O.le (K.mul n0 (I K w l f))
    (K.add (K.mul (K.mul τ c) (I K w' l' (fun y => f (φ y)))) (K.mul (K.add (K.add e' (K.mul e (I K w' l' (fun _ => K.one)))) (K.mul d m)) (I K w l (fun _ => K.one)))) := by
  rw [K.mul_assoc, ← db K O w l w' l' φ k f c τ n0 n1 e e' d m h, ← I_c, ← I_c, ← I_c, ← I_ad]
  refine I_mo K O w l w0 _ _ (fun x => ?_)
  refine O.le_trans _ _ _ (h.cl x) ?_
  have a := I_mo K O w' l' w0' _ _ (h.lo x)
  rw [I_ad, I_ad, I_c, I_c, I_c, ou] at a
  have q := ml K O _ _ _ dn (h.mm x)
  generalize I K w' l' (fun _ => K.one) = j at a ⊢
  generalize I K w' l' (k x) = s at a q ⊢
  generalize I K w' l' (fun y => K.mul (k x y) (f (φ y))) = u at a ⊢
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ a) (to_sub K O _ _ q)) (by lib_ring)
end

open LibRat Open.YangMillsC.RatORing

/-- **the two sums agree up to τ² κ** -/
theorem nr_be {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A) (k : A → B → Q) (f : A → Q) (c τ n0 n1 e e' d m b κ δ : Q)
    (w0 : ∀ z, ratO.le ratR.zero (w z)) (w0' : ∀ z, ratO.le ratR.zero (w' z)) (f0 : ∀ x, ratO.le ratR.zero (f x)) (b0 : ratO.le ratR.zero b) (dn : ratO.le ratR.zero d)
    (h : Be ratR ratO w l w' l' φ k f c τ n0 n1 e e' d m) (t0 : YMChain.Pos ratR ratO τ)
    (p1 : YMChain.Pos ratR ratO (ratR.mul (ratR.add ratR.one δ) n1)) (p0 : YMChain.Pos ratR ratO (ratR.mul (ratR.add ratR.one (ratR.neg δ)) n0))
    (h1 : ratO.le (ratR.mul (ratR.add (ratR.add (ratR.mul τ e') (ratR.mul e (I ratR w' l' (fun _ => ratR.one)))) (ratR.mul d m)) (I ratR w l (fun _ => ratR.one))) (ratR.mul δ (ratR.mul (ratR.mul τ n1) (I ratR w l f))))
    (h0 : ratO.le (ratR.mul (ratR.add (ratR.add e' (ratR.mul e (I ratR w' l' (fun _ => ratR.one)))) (ratR.mul d m)) (I ratR w l (fun _ => ratR.one))) (ratR.mul δ (ratR.mul n0 (I ratR w l f))))
    (hb : ratR.mul b (ratR.mul τ (ratR.mul (ratR.add ratR.one δ) n1)) = c)
    (hk : ratO.le (ratR.mul (ratR.add ratR.one δ) n1) (ratR.mul κ (ratR.mul (ratR.add ratR.one (ratR.neg δ)) n0))) :
    MeasLoss.Nr w l (fun y => ratR.mul b (w' y)) l' φ (ratR.mul (ratR.mul τ τ) κ) f := by
  have a := ratO.le_trans _ _ _ (be_up ratR ratO w l w' l' φ k f c τ n0 n1 e e' d m w0 w0' t0.1 dn h) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) h1)
  have d := ratO.le_trans _ _ _ (be_lo ratR ratO w l w' l' φ k f c τ n0 n1 e e' d m w0 w0' dn h) (ratO.add_le_add _ _ _ _ (ratO.le_refl _) h0)
  have j0 := I_nn ratR ratO w' l' w0' (fun y => f (φ y)) (fun y => f0 (φ y))
  unfold MeasLoss.Nr
  rw [I_w]
  rw [← hb] at a d
  generalize I ratR w' l' (fun y => f (φ y)) = jf at a d j0 ⊢
  generalize I ratR w l f = i at a d ⊢
  constructor
  · refine B3Box.cancelN ratR ratO (ratR.mul τ (ratR.mul (ratR.add ratR.one δ) n1)) _ _ (B2Box.pos_mul ratR ratO _ _ t0 p1) ?_
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring)
  · refine B3Box.cancelN ratR ratO (ratR.mul (ratR.add ratR.one (ratR.neg δ)) n0) _ _ p0 ?_
    have g := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0.1 t0.1) (ratO.mul_nonneg _ _ b0 j0)) (to_sub ratR ratO _ _ hk)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d) g) (by lib_ring)

end BumpErr
#print axioms BumpErr.db
#print axioms BumpErr.be_up
#print axioms BumpErr.be_lo
#print axioms BumpErr.nr_be
