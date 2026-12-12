/-
  lib/ProdFund.lean — T46 shared library: the top class of a product is nonzero (agent1 SC S4e/S4h). If γ, γ' are
  cycles of P- and Q-simplices (P + Q ≥ 1) with ⟨φ, γ⟩ = 1 and ⟨ψ, γ'⟩ = 1 (φ normalized), then no nonzero
  multiple of φ × ψ is a coboundary.
    prod_pair      ⟨φ × ψ, γ ×_EZ γ'⟩ = 1
    prod_fund      c (φ × ψ) = δχ pointwise ⇒ c = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KunMatrix

namespace LibProdFund
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibEZChain LibEZChainBd LibKunMatrix

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)
  (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
theorem prod_pair (P Q : Nat) (φ ψ : List Nat → R) (γ γ' : Chn R) (hφn : Normal K φ) (hn : AllN P γ) (hn' : AllN Q γ')
    (h1 : ev K φ γ = K.one) (h2 : ev K ψ γ' = K.one) :
    ev K (cross K p1 p2 P φ ψ) (ezc K pr P Q γ γ') = K.one := by
  rw [kun_pair K pr p1 p2 hp1 hp2 P Q φ ψ hφn γ' hn' γ hn, h1, h2]; lib_ring

include hp1 hp2 in
/-- **the top class of a product is nonzero.** -/
theorem prod_fund (P Q : Nat) (hPQ : 1 ≤ P + Q) (φ ψ : List Nat → R) (γ γ' : Chn R) (hφn : Normal K φ)
    (hn : AllN P γ) (hn' : AllN Q γ')
    (hc : ∀ f, ev K f (bdc K P γ) = K.zero) (hc' : ∀ f, ev K f (bdc K Q γ') = K.zero)
    (h1 : ev K φ γ = K.one) (h2 : ev K ψ γ' = K.one)
    (c : R) (χ : List Nat → R) (hrel : ∀ σ, K.mul c (cross K p1 p2 P φ ψ σ) = cob K (P + Q) χ σ) : c = K.zero := by
  have h0 := prod_cycle K pr P Q hPQ χ γ γ' hn hn' hc hc'
  rw [ev_congr K _ _ (fun σ => (hrel σ).symm), ev_mul, prod_pair K pr p1 p2 hp1 hp2 P Q φ ψ γ γ' hφn hn hn' h1 h2] at h0
  rw [← h0]; lib_ring

end LibProdFund

#print axioms LibProdFund.prod_pair
#print axioms LibProdFund.prod_fund
