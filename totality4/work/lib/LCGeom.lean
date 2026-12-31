/-
  lib/LCGeom.lean — T46 shared library (G994–G996): complete homogeneous symmetric polynomials of positive values are log-concave.

  Ordered commutative ring (YMChain.ORing):
    cv_nonneg, cv_pos_ord   convolutions of nonnegative / positive sequences are nonnegative / positive
    geom_lc                 x > 0 ⇒ (xⁿ) positive log-concave (with equality)
    hs x l                  generating sequence of ∏ 1/(1 − x_i t): hs x [] = (xⁿ), hs x (y :: l) = (yⁿ) ⋆ hs x l
    hs_lc                   h_k(x, l) positive log-concave in k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCConv
import lib.LCHeat

namespace LibLCGeom
open DetChain LibRing LibNewton YMChain LibLCSpread LibLCHeat LibLCConv

variable {R : Type} (K : CRing R) (O : ORing K)

theorem add_ne_zero_of_pos (x y : R) (hx : Pos K O x) (hy : O.le K.zero y) : K.add x y ≠ K.zero := by
  intro h
  have h1 := O.add_le_add _ _ _ _ (O.le_refl x) hy
  rw [show K.add x K.zero = x by lib_ring, h] at h1
  exact hx.2 (O.le_antisymm _ _ h1 hx.1)

theorem cv_nonneg : ∀ (k : Nat) (f g : Nat → R), (∀ i, O.le K.zero (f i)) → (∀ j, O.le K.zero (g j)) → O.le K.zero (cv K f g k)
  | 0, f, g, hf, hg => O.mul_nonneg _ _ (hf 0) (hg 0)
  | k + 1, f, g, hf, hg => by
    have h := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (hf 0) (hg (k + 1))) (cv_nonneg k (fun i => f (i + 1)) g (fun i => hf (i + 1)) hg)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h
    exact h

theorem mul_pos (x y : R) (hx : Pos K O x) (hy : Pos K O y) : Pos K O (K.mul x y) :=
  ⟨O.mul_nonneg _ _ hx.1 hy.1, fun e => hy.2 (O.pos_mul_eq_zero _ _ hx.1 hx.2 e)⟩

theorem cv_pos_ord (f g : Nat → R) (hf : ∀ i, Pos K O (f i)) (hg : ∀ j, Pos K O (g j)) (k : Nat) : Pos K O (cv K f g k) := by
  cases k with
  | zero => exact mul_pos K O _ _ (hf 0) (hg 0)
  | succ k =>
    refine ⟨cv_nonneg K O (k + 1) f g (fun i => (hf i).1) (fun j => (hg j).1), ?_⟩
    exact add_ne_zero_of_pos K O _ _ (mul_pos K O _ _ (hf 0) (hg (k + 1)))
      (cv_nonneg K O k (fun i => f (i + 1)) g (fun i => (hf (i + 1)).1) (fun j => (hg j).1))

theorem geom_lc (x : R) (hx : Pos K O x) :
    (∀ n, Pos K O (pw K x n)) ∧ ∀ n, O.le (K.mul (pw K x n) (pw K x (n + 2))) (K.mul (pw K x (n + 1)) (pw K x (n + 1))) := by
  refine ⟨fun n => pw_pos K O x hx.1 hx.2 n, fun n => ?_⟩
  rw [← LibQBinom.pw_add', ← LibQBinom.pw_add', show n + (n + 2) = n + 1 + (n + 1) by lib_nat]
  exact O.le_refl _

/-- Complete homogeneous symmetric sequence: coefficients of ∏ 1/(1 − x_i t) over x :: l. -/
def hs (x : R) : List R → Nat → R
  | [] => pw K x
  | y :: l => cv K (pw K y) (hs x l)

/-- **h_k(x₁, …, x_m) is log-concave in k** for positive x_i. -/
theorem hs_lc (x : R) (hx : Pos K O x) : ∀ l : List R, (∀ y, y ∈ l → Pos K O y) →
    (∀ n, Pos K O (hs K x l n)) ∧ ∀ n, O.le (K.mul (hs K x l n) (hs K x l (n + 2))) (K.mul (hs K x l (n + 1)) (hs K x l (n + 1)))
  | [], _ => geom_lc K O x hx
  | y :: l, h => by
    have ih := hs_lc x hx l (fun z hz => h z (List.Mem.tail y hz))
    have g := geom_lc K O y (h y (List.Mem.head l))
    exact ⟨fun n => cv_pos_ord K O _ _ g.1 ih.1 n, fun n => conv_logconcave K O (hs K x l) (pw K y) ih.1 ih.2 g.1 g.2 n⟩

end LibLCGeom

#print axioms LibLCGeom.cv_pos_ord
#print axioms LibLCGeom.geom_lc
#print axioms LibLCGeom.hs_lc

#print axioms LibLCGeom.add_ne_zero_of_pos
#print axioms LibLCGeom.cv_nonneg
#print axioms LibLCGeom.mul_pos
