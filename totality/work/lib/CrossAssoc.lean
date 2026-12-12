/-
  lib/CrossAssoc.lean — T46 shared library: associativity and naturality of the cross product of simplicial
  cochains (agent1 SC S4e; lib/CrossProd).
    pull_ext          f = g pointwise ⇒ f^* = g^*
    cross_assoc       vertex codes of (X × Y) × Z and X × (Y × Z) with matching projections ⇒ (φ × ψ) × χ = φ × (ψ × χ)
    cross_natural     F^*(φ × ψ) = f^*φ × g^*ψ when p1 ∘ F = f ∘ p1', p2 ∘ F = g ∘ p2'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossProd

namespace LibCrossAssoc
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCochainMap LibPullCohom LibCrossProd

theorem map_ext' {f g : Nat → Nat} (h : ∀ x, f x = g x) : ∀ σ : List Nat, σ.map f = σ.map g
  | [] => rfl
  | x :: l => by show f x :: l.map f = g x :: l.map g; rw [h x, map_ext' h l]

variable {R : Type} (K : CRing R)

theorem pull_ext {f g : Nat → Nat} (h : ∀ x, f x = g x) (φ : List Nat → R) (σ : List Nat) : pull f φ σ = pull g φ σ := by
  show φ (σ.map f) = φ (σ.map g); rw [map_ext' h]

/-- **Associativity of the cross product.** a : XYZ → XY, c : XYZ → Z, p1, p2 on XY; b : XYZ → X, e : XYZ → YZ,
    q1, q2 on YZ, with p1 ∘ a = b, p2 ∘ a = q1 ∘ e, c = q2 ∘ e. -/
theorem cross_assoc (a c p1 p2 b e q1 q2 : Nat → Nat) (h1 : ∀ x, p1 (a x) = b x) (h2 : ∀ x, p2 (a x) = q1 (e x))
    (h3 : ∀ x, c x = q2 (e x)) (p q : Nat) (φ ψ χ : List Nat → R) (σ : List Nat) :
    cross K a c (q + p) (cross K p1 p2 p φ ψ) χ σ = cross K b e p φ (cross K q1 q2 q ψ χ) σ := by
  show cup K (q + p) (pull a (cup K p (pull p1 φ) (pull p2 ψ))) (pull c χ) σ
    = cup K p (pull b φ) (pull e (cup K q (pull q1 ψ) (pull q2 χ))) σ
  have l : ∀ τ, pull a (cup K p (pull p1 φ) (pull p2 ψ)) τ = cup K p (pull b φ) (pull e (pull q1 ψ)) τ := fun τ => by
    rw [pull_cup]
    show K.mul (pull a (pull p1 φ) (τ.take (p + 1))) (pull a (pull p2 ψ) (τ.drop p))
      = K.mul (pull b φ (τ.take (p + 1))) (pull e (pull q1 ψ) (τ.drop p))
    rw [← pull_comp a p1, ← pull_comp a p2, pull_ext h1, pull_ext h2, pull_comp e q1]
  have r : ∀ τ, pull e (cup K q (pull q1 ψ) (pull q2 χ)) τ = cup K q (pull e (pull q1 ψ)) (pull c χ) τ := fun τ => by
    rw [pull_cup]
    show K.mul (pull e (pull q1 ψ) (τ.take (q + 1))) (pull e (pull q2 χ) (τ.drop q))
      = K.mul (pull e (pull q1 ψ) (τ.take (q + 1))) (pull c χ (τ.drop q))
    rw [← pull_comp e q2, pull_ext (fun x => (h3 x).symm)]
  show K.mul (pull a (cup K p (pull p1 φ) (pull p2 ψ)) (σ.take (q + p + 1))) (pull c χ (σ.drop (q + p)))
    = K.mul (pull b φ (σ.take (p + 1))) (pull e (cup K q (pull q1 ψ) (pull q2 χ)) (σ.drop p))
  rw [l, r]
  exact cup_assoc K p q (pull b φ) (pull e (pull q1 ψ)) (pull c χ) σ

/-- **Naturality.** -/
theorem cross_natural (F f g p1 p2 p1' p2' : Nat → Nat) (h1 : ∀ x, p1 (F x) = f (p1' x)) (h2 : ∀ x, p2 (F x) = g (p2' x))
    (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    pull F (cross K p1 p2 p φ ψ) σ = cross K p1' p2' p (pull f φ) (pull g ψ) σ := by
  show pull F (cup K p (pull p1 φ) (pull p2 ψ)) σ = cup K p (pull p1' (pull f φ)) (pull p2' (pull g ψ)) σ
  rw [pull_cup]
  show K.mul (pull F (pull p1 φ) (σ.take (p + 1))) (pull F (pull p2 ψ) (σ.drop p))
    = K.mul (pull p1' (pull f φ) (σ.take (p + 1))) (pull p2' (pull g ψ) (σ.drop p))
  rw [← pull_comp, ← pull_comp, ← pull_comp p1' f, ← pull_comp p2' g, pull_ext h1, pull_ext h2]

end LibCrossAssoc

#print axioms LibCrossAssoc.map_ext'
#print axioms LibCrossAssoc.pull_ext
#print axioms LibCrossAssoc.cross_assoc
#print axioms LibCrossAssoc.cross_natural
