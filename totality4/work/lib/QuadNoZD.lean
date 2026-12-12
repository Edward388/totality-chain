/-
  lib/QuadNoZD.lean — T46 shared library: a commutative ring with decidable equality in which nonzero elements
  are invertible has no zero divisors; applied to F_p[√n] (lib/QuadField):
    field_nozd    (∀ x ≠ 0, ∃ y, x y = 1) ⇒ NoZD
    quad_one_ne   1 ≠ 0 in R[√n] when 1 ≠ 0 in R
    quad_nozd     F_p[√n] (n a non-residue) has no zero divisors
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairList

namespace LibQuadNoZD
open DetChain LibRing LibQuadRing

theorem field_nozd {S : Type} [DecidableEq S] (K' : CRing S) (hinv : ∀ x : S, x ≠ K'.zero → ∃ y, K'.mul x y = K'.one) :
    NoZD K' := fun x y h =>
  match decEq x K'.zero with
  | isTrue hx => Or.inl hx
  | isFalse hx =>
    match hinv x hx with
    | ⟨x', hx'⟩ => Or.inr (calc y = K'.mul (K'.mul x x') y := by rw [hx']; lib_ring
        _ = K'.mul x' (K'.mul x y) := by lib_ring
        _ = K'.zero := by rw [h]; lib_ring)

variable {R : Type} [DecidableEq R] (K : CRing R) (n : R)

omit [DecidableEq R] in
theorem quad_one_ne (h10 : K.one ≠ K.zero) : (quad K n).one ≠ (quad K n).zero := fun h =>
  h10 (congrArg Prod.fst h)

theorem quad_nozd (hK : NoZD K) (h10 : K.one ≠ K.zero) (h2 : K.one ≠ K.neg K.one)
    (hinv : ∀ x : R, x ≠ K.zero → ∃ y, K.mul x y = K.one) (k m : Nat) (hm : 0 < m) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (hn : pw K n m = K.neg K.one) : NoZD (quad K n) :=
  field_nozd (quad K n) (LibQuadField.quad_field K n hK h10 h2 hinv k m hm hk hall hn)

end LibQuadNoZD

#print axioms LibQuadNoZD.field_nozd
#print axioms LibQuadNoZD.quad_one_ne
#print axioms LibQuadNoZD.quad_nozd
