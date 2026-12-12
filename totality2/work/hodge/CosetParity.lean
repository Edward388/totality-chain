/-
  hodge/CosetParity.lean — T41 (goal G529b-c, general 2-power order): for an odd character χ of order 2^k with
  p ≡ 2^k + 1 (mod 2^{k+1}) the coefficients of Σ aχ(a) in the basis 1, ζ, …, ζ^{2^{k−1}−1} of Z[ζ_{2^k}] are,
  mod 2, the sums of the cosets C of the index-2^{k−1} subgroup (which contains −1, so each C is symmetric under
  a ↦ p − a and has 2u elements, u = (p − 1)/2^k odd). By hodge/QuarticParity.sym_sum:
    coset_sum   Σ_C a = p·u
    coset_odd   p = 2r + 1, u = 2v + 1 ⇒ Σ_C a is odd
    coset_ne    a split C = C⁺ ∪ C⁻ (χ = ζ^j, χ = −ζ^j) has unequal sums: the ζ^j-coefficient of Σ aχ(a) is odd,
  so Σ aχ(a) ≠ 0 (B_{1,χ} ≠ 0) for every such χ. Lean 4 core plus hodge/QuarticParity.
-/
import hodge.QuarticParity

namespace CosetParity
open RealCharParity QuarticParity

theorem coset_sum (s : Nat → Bool) (m u : Nat) (h0 : s 0 = false) (hs : ∀ a b, a + b = m + 1 → s a = s b)
    (hk : cnt s (m + 1) = 2 * u) : sp s (m + 1) = (m + 1) * u := by
  have e := sym_sum s m h0 hs
  have f : (m + 1) * (2 * u) = 2 * ((m + 1) * u) :=
    NatNorm.sound [m, u] (.mul (.add (.var 0) (.lit 1)) (.mul (.lit 2) (.var 1)))
      (.mul (.lit 2) (.mul (.add (.var 0) (.lit 1)) (.var 1))) rfl
  rw [hk, f] at e
  exact TorsionImage.half_cancel _ _ e

theorem coset_odd (s : Nat → Bool) (r v : Nat) (h0 : s 0 = false)
    (hs : ∀ a b, a + b = (2 * r) + 1 → s a = s b) (hk : cnt s ((2 * r) + 1) = 2 * (2 * v + 1)) :
    sp s ((2 * r) + 1) = 2 * (2 * r * v + r + v) + 1 := by
  rw [coset_sum s (2 * r) (2 * v + 1) h0 hs hk]
  exact NatNorm.sound [r, v]
    (.mul (.add (.mul (.lit 2) (.var 0)) (.lit 1)) (.add (.mul (.lit 2) (.var 1)) (.lit 1)))
    (.add (.mul (.lit 2) (.add (.add (.mul (.mul (.lit 2) (.var 0)) (.var 1)) (.var 0)) (.var 1))) (.lit 1)) rfl

/-- **Unequal halves**: the coefficient Σ_{C⁺} a − Σ_{C⁻} a of Σ aχ(a) is odd, hence nonzero. -/
theorem coset_ne (s : Nat → Bool) (r v x y : Nat) (h0 : s 0 = false)
    (hs : ∀ a b, a + b = (2 * r) + 1 → s a = s b) (hk : cnt s ((2 * r) + 1) = 2 * (2 * v + 1))
    (hxy : x + y = sp s ((2 * r) + 1)) : x ≠ y := fun h => by
  rw [coset_odd s r v h0 hs hk, h, ← Nat.two_mul] at hxy
  exact TorsionImage.odd_ne_even _ _ hxy.symm

end CosetParity

#print axioms CosetParity.coset_sum
#print axioms CosetParity.coset_odd
#print axioms CosetParity.coset_ne
