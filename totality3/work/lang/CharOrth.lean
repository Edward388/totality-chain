/-
  lang/CharOrth — T43, cycle 21 (GL1): orthogonality of characters of a finite group.

  G a finite group listed once each (FiniteRecChain.Complete), χ : G → R multiplicative, R without zero divisors.
    char_sum_zero   χ(g) ≠ 1 for some g  ⇒  Σ_x χ(x) = 0
    char_sum_one    χ ≡ 1                 ⇒  Σ_x χ(x) = |G|
  For G = (ℤ/N)^× these are the orthogonality relations of Dirichlet characters (the GL1 automorphic forms of ℚ),
  the algebraic input of Dirichlet's theorem on primes in progressions.

  Lean 4 core only, proofs by hand, no axioms.
-/
import FiniteRecChain

namespace CharOrth

open YMChain FiniteRecChain

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G)

theorem char_sum_zero (hR : DetChain.NoZD Rg) (els : List G) (hc : Complete Rg els) (χ : G → R)
    (hmul : ∀ x y, χ (K.mul x y) = Rg.mul (χ x) (χ y)) (g : G) (hg : χ g ≠ Rg.one) :
    sumK Rg χ els = Rg.zero := by
  -- Σ χ(g x) = Σ χ(x)
  have hre := reindex Rg els hc (K.mul g) (K.mul (K.inv g))
    (fun x => by rw [← K.assoc, K.inv_mul, K.one_mul]) (fun y => by rw [← K.assoc, K.mul_inv, K.one_mul]) χ
  have e : sumK Rg (fun x => χ (K.mul g x)) els = Rg.mul (χ g) (sumK Rg χ els) := by
    rw [mul_sumK]; exact sumK_ext Rg _ _ (fun x => hmul g x) els
  rw [e] at hre
  -- (χ(g) − 1) Σ = 0
  have e2 : Rg.mul (Rg.add (χ g) (Rg.neg Rg.one)) (sumK Rg χ els) = Rg.zero := by
    rw [DetChain.right_distrib, hre, DetChain.neg_mul_left, Rg.one_mul, Rg.add_neg]
  cases hR _ _ e2 with
  | inl h =>
    exfalso; apply hg
    have h' : Rg.add (Rg.add (χ g) (Rg.neg Rg.one)) Rg.one = Rg.add Rg.zero Rg.one := congrArg (fun z => Rg.add z Rg.one) h
    rw [Rg.add_assoc, DetChain.add_neg' Rg Rg.one, DetChain.add_zero', Rg.zero_add] at h'
    exact h'
  | inr h => exact h

omit [DecidableEq G] in
theorem char_sum_one (els : List G) (χ : G → R) (h1 : ∀ x, χ x = Rg.one) :
    sumK Rg χ els = sumK Rg (fun _ => Rg.one) els :=
  sumK_ext Rg _ _ h1 els

end CharOrth

#print axioms CharOrth.char_sum_zero
#print axioms CharOrth.char_sum_one
