/-
  lib/QuadField.lean — T46 shared library: R[√n] is a field when R is a prime field F_p (every element fixed by the
  Frobenius, nonzero elements invertible) and n is a non-residue (p = 2m + 1, m > 0, n^m = −1):
    qnorm_zero   N(a, b) = a² − n b² = 0 ⇒ a = 0 ∧ b = 0
    quad_inv     N(a, b) · s = 1 ⇒ (a, b) · (a s, −b s) = 1
    quad_field   (a, b) ≠ 0 ⇒ ∃ y, (a, b) · y = 1         (so quad K n is a concrete F_(p²))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadFrob

namespace LibQuadField
open DetChain LibRing LibQuadRing

variable {R : Type} [DecidableEq R] (K : CRing R) (n : R)

theorem qnorm_zero (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (k m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (a b : R)
    (h : qnorm K n (a, b) = K.zero) : a = K.zero ∧ b = K.zero := by
  have hab : K.mul a a = K.mul n (K.mul b b) := by
    have e : K.mul a a = K.add (qnorm K n (a, b)) (K.mul n (K.mul b b)) := by
      show _ = K.add (K.add (K.mul a a) (K.neg (K.mul n (K.mul b b)))) (K.mul n (K.mul b b)); lib_ring
    rw [e, h]; lib_ring
  match decEq b K.zero with
  | isTrue hb0 =>
    refine ⟨?_, hb0⟩
    have : K.mul a a = K.zero := by rw [hab, hb0]; lib_ring
    cases hK _ _ this with
    | inl h' => exact h'
    | inr h' => exact h'
  | isFalse hb0 =>
    match hinv b hb0 with
    | ⟨y, hy⟩ =>
      exact absurd (LibNonresNoRoot.nonres_no_root K hK h10 h2 k m hm hk (K.mul a y) n
        (calc K.mul (K.mul a y) (K.mul a y) = K.mul (K.mul a a) (K.mul y y) := by lib_ring
          _ = K.mul n (K.mul (K.mul b y) (K.mul b y)) := by rw [hab]; lib_ring
          _ = n := by rw [hy]; lib_ring) hn (hall _)) (fun h => h)

omit [DecidableEq R] in
theorem quad_inv (a b s : R) (hs : K.mul (qnorm K n (a, b)) s = K.one) :
    (quad K n).mul (a, b) (K.mul a s, K.neg (K.mul b s)) = (quad K n).one := by
  apply Prod.ext
  · show K.add (K.mul a (K.mul a s)) (K.mul n (K.mul b (K.neg (K.mul b s)))) = K.one
    rw [← hs]; show _ = K.mul (K.add (K.mul a a) (K.neg (K.mul n (K.mul b b)))) s; lib_ring
  · show K.add (K.mul a (K.neg (K.mul b s))) (K.mul b (K.mul a s)) = K.zero; lib_ring

/-- **F_p[√n] is a field.** -/
theorem quad_field (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (k m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) (x : R × R) (hx : x ≠ (quad K n).zero) :
    ∃ y, (quad K n).mul x y = (quad K n).one := by
  have hN : qnorm K n (x.1, x.2) ≠ K.zero := fun h0 =>
    match qnorm_zero K n hK h10 h2 hinv k m hm hk hall hn x.1 x.2 h0 with
    | ⟨h1, h2'⟩ => hx (Prod.ext h1 h2')
  match hinv _ hN with
  | ⟨s, hs⟩ => exact ⟨_, quad_inv K n x.1 x.2 s hs⟩

end LibQuadField

#print axioms LibQuadField.qnorm_zero
#print axioms LibQuadField.quad_inv
#print axioms LibQuadField.quad_field
