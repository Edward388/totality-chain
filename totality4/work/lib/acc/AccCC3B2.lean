/-
  lib/acc/AccCC3B2.lean — T46 shared library, P vs NP cell 5' (round 643). **MOD_3 circuits of any depth need
  linearly many gates for the second count bit.** A circuit with r gates in topological order, gate k computing
  f k (md 3 (sum_j a k j x_j + sum_(i<k) w k i g_i)) from the inputs and the earlier gates (any tables f k, any
  weights), and an arbitrary output function F of the list of gate values: if it computes bit 1 of the input count on
  {0,1}^n then n < 18 (r + 1) (cc3_b2). Reason: inputs with equal input parts sum_j a k j x_j mod 3 for all k get
  equal gate values (gl_eq, by induction along the gates), so AccB2Forms.b2_forms_lin applies to the r input parts.
    gl, gl_eq, cc3_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Forms
namespace LibAccCC3B2
set_option autoImplicit false
open LibAccEisRun (cnt lf)
open LibAccB2Forms (bit1 b2_forms_lin)
open LibMod (md)

/-- Gate values, newest gate first: gate k reads lf (a k) x from the inputs and lf (w k) of the earlier gate values. -/
def gl (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (x : List Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => f k (md 3 (lf (a k) x + lf (w k) (gl a w f x k))) :: gl a w f x k

theorem gl_eq (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (x y : List Bool) (r : Nat)
    (h : ∀ g, g < r → md 3 (lf (a g) x) = md 3 (lf (a g) y)) : ∀ k, k ≤ r → gl a w f x k = gl a w f y k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := gl_eq a w f x y r h k (Nat.le_of_succ_le hk)
    show f k (md 3 (lf (a k) x + lf (w k) (gl a w f x k))) :: gl a w f x k
      = f k (md 3 (lf (a k) y + lf (w k) (gl a w f y k))) :: gl a w f y k
    have h3 : (0 : Nat) < 3 := Nat.succ_pos 2
    rw [ih, ← LibMod.md_add_l h3 (lf (a k) x), h k hk, LibMod.md_add_l h3]

/-- **Any-depth MOD_3 circuit with r gates computing b2 on n inputs: n < 18 (r + 1).** -/
theorem cc3_b2 (n r : Nat) (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (F : List Bool → Bool)
    (hC : ∀ x : List Bool, x.length = n → F (gl a w f x r) = bit1 (cnt x)) : n < 18 * (r + 1) := by
  apply b2_forms_lin n r a
  intro x y hx hy hm
  rw [← hC x hx, ← hC y hy, gl_eq a w f x y r hm r (Nat.le_refl r)]

end LibAccCC3B2

#print axioms LibAccCC3B2.gl
#print axioms LibAccCC3B2.gl_eq
#print axioms LibAccCC3B2.cc3_b2
