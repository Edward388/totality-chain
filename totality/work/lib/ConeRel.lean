/-
  lib/ConeRel.lean — T46 shared library: a subcomplex that is a cone on a vertex is acyclic (agent1 SC S4:
  stars and simplices; lib/ConeVertex restricted to a subcomplex). L is a Boolean predicate on ordered simplices with
  L σ ⇒ L (v :: σ).
    cone_rel     δφ = 0 on L ⇒ φ = δ(H_v φ) on L
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeVertex

namespace LibConeRel
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibConeVertex

variable {R : Type} (K : CRing R)

/-- **A cone subcomplex is acyclic**: a cocycle on L is the coboundary of its cone on L. -/
theorem cone_rel (L : List Nat → Bool) (v n : Nat) (hL : ∀ σ, L σ = true → L (v :: σ) = true) (φ : List Nat → R)
    (hφ : ∀ σ, L σ = true → cob K (n + 1) φ σ = K.zero) (σ : List Nat) (hσ : L σ = true) :
    φ σ = cob K n (hc v φ) σ := by
  rw [← cone_htpy K v n φ σ, hφ _ (hL σ hσ)]; lib_ring

end LibConeRel

#print axioms LibConeRel.cone_rel
