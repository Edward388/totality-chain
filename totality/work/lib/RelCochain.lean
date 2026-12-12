/-
  lib/RelCochain.lean — T46 shared library: relative simplicial cochains (agent1 SC S4: pairs (X, L), compact
  supports for Poincaré duality). A subcomplex is a Boolean predicate L on ordered simplices closed under faces;
  a cochain is relative when it vanishes on L.
    rel_sum          a finite sum of zeros is zero
    rel_cob          L closed under faces, φ relative ⇒ δφ relative
    rel_cup_l        L closed under front faces, φ relative ⇒ φ ∪_p ψ relative
    rel_cup_r        L closed under back faces, ψ relative ⇒ φ ∪_p ψ relative
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SimpCob

namespace LibRelCochain
open DetChain LibRing LibSum SimpCup SimpCob

variable {R : Type} (K : CRing R)

/-- φ vanishes on the subcomplex L. -/
def Rel (L : List Nat → Bool) (φ : List Nat → R) : Prop := ∀ σ, L σ = true → φ σ = K.zero

theorem rel_sum (f : Nat → R) (n : Nat) (h : ∀ i, i < n → f i = K.zero) : sum (toSemi K) f (rng n) = K.zero :=
  (sum_ext_lt K f (fun _ => K.zero) n h).trans (sum_zero (toSemi K) (rng n))

theorem rel_cob (L : List Nat → Bool) (hL : ∀ σ i, L σ = true → L (del σ i) = true) (n : Nat) (φ : List Nat → R)
    (hφ : Rel K L φ) : Rel K L (cob K n φ) := fun σ hσ =>
  rel_sum K _ (n + 1) (fun i _ => by
    show K.mul (sg K i) (φ (del σ i)) = K.zero
    rw [hφ _ (hL σ i hσ)]; lib_ring)

theorem rel_cup_l (L : List Nat → Bool) (hL : ∀ σ k, L σ = true → L (σ.take k) = true) (p : Nat)
    (φ ψ : List Nat → R) (hφ : Rel K L φ) : Rel K L (cup K p φ ψ) := fun σ hσ => by
  show K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p)) = K.zero
  rw [hφ _ (hL σ (p + 1) hσ)]; lib_ring

theorem rel_cup_r (L : List Nat → Bool) (hL : ∀ σ k, L σ = true → L (σ.drop k) = true) (p : Nat)
    (φ ψ : List Nat → R) (hψ : Rel K L ψ) : Rel K L (cup K p φ ψ) := fun σ hσ => by
  show K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p)) = K.zero
  rw [hψ _ (hL σ p hσ)]; lib_ring

end LibRelCochain

#print axioms LibRelCochain.rel_sum
#print axioms LibRelCochain.rel_cob
#print axioms LibRelCochain.rel_cup_l
#print axioms LibRelCochain.rel_cup_r
