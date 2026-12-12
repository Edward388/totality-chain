/-
  lib/CrossDiag.lean — T46 shared library: the cross product pulled back along a vertex map into the product,
  and its units (agent1 SC S4e, Künneth).
    pull_cross     if p1 ∘ h = f and p2 ∘ h = g, then h^*(φ × ψ) = f^*φ ∪_p g^*ψ
    diag_cross     for a diagonal d (p1 ∘ d = id, p2 ∘ d = id): d^*(φ × ψ) = φ ∪_p ψ
    one_cross      1 × ψ = p2^*ψ
    cross_one      φ × 1 = p1^*φ on simplices with p + 1 vertices
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossAssoc

namespace LibCrossDiag
open DetChain SimpCup LibSimpCochainMap LibPullCohom LibCrossProd LibCrossAssoc

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

theorem pull_cross (h f g : Nat → Nat) (h1 : ∀ x, p1 (h x) = f x) (h2 : ∀ x, p2 (h x) = g x)
    (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    pull h (cross K p1 p2 p φ ψ) σ = cup K p (pull f φ) (pull g ψ) σ := by
  show pull h (cup K p (pull p1 φ) (pull p2 ψ)) σ = cup K p (pull f φ) (pull g ψ) σ
  rw [pull_cup]
  show K.mul (pull h (pull p1 φ) (σ.take (p + 1))) (pull h (pull p2 ψ) (σ.drop p))
    = K.mul (pull f φ (σ.take (p + 1))) (pull g ψ (σ.drop p))
  rw [← pull_comp h p1, ← pull_comp h p2, pull_ext h1, pull_ext h2]

theorem diag_cross (d : Nat → Nat) (h1 : ∀ x, p1 (d x) = x) (h2 : ∀ x, p2 (d x) = x)
    (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    pull d (cross K p1 p2 p φ ψ) σ = cup K p φ ψ σ := by
  rw [pull_cross K p1 p2 d (fun x => x) (fun x => x) h1 h2]
  show K.mul (pull (fun x => x) φ (σ.take (p + 1))) (pull (fun x => x) ψ (σ.drop p))
    = K.mul (φ (σ.take (p + 1))) (ψ (σ.drop p))
  rw [pull_id, pull_id]

theorem one_cross (ψ : List Nat → R) (σ : List Nat) : cross K p1 p2 0 (one0 K) ψ σ = pull p2 ψ σ := by
  show K.mul K.one (pull p2 ψ (σ.drop 0)) = pull p2 ψ σ
  exact K.one_mul _

theorem cross_one (p : Nat) (φ : List Nat → R) (σ : List Nat) (h : σ.length = p + 1) :
    cross K p1 p2 p φ (one0 K) σ = pull p1 φ σ :=
  cup_one K p (pull p1 φ) σ h

end LibCrossDiag

#print axioms LibCrossDiag.pull_cross
#print axioms LibCrossDiag.diag_cross
#print axioms LibCrossDiag.one_cross
#print axioms LibCrossDiag.cross_one
