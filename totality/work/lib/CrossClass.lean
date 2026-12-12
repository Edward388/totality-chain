/-
  lib/CrossClass.lean — T46 shared library: the cross product is well defined on cohomology classes
  (agent1 SC S4e, Künneth).
    cross_class_l   φ' = φ + δχ, ψ a cocycle  ⇒  φ' × ψ = φ × ψ + δ(χ × ψ)
    cross_class_r   ψ' = ψ + δχ, φ a cocycle  ⇒  φ × ψ' = φ × ψ + (−1)^p δ(φ × χ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossAdd

namespace LibCrossClass
open DetChain SimpCup SimpCob LibSimpCap LibSimpCochainMap LibCrossProd LibCrossAdd

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

theorem cross_class_l (p q : Nat) (φ φ' χ ψ : List Nat → R)
    (hφ : ∀ σ, φ' σ = K.add (φ σ) (cob K (p + 1) χ σ)) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (σ : List Nat) :
    cross K p1 p2 (p + 1) φ' ψ σ
      = K.add (cross K p1 p2 (p + 1) φ ψ σ) (cob K (p + 1 + q) (cross K p1 p2 p χ ψ) σ) := by
  have e : cross K p1 p2 (p + 1) φ' ψ σ = cross K p1 p2 (p + 1) (cadd K φ (cob K (p + 1) χ)) ψ σ := by
    show K.mul (φ' ((σ.take (p + 1 + 1)).map p1)) (ψ ((σ.drop (p + 1)).map p2))
      = K.mul (K.add (φ ((σ.take (p + 1 + 1)).map p1)) (cob K (p + 1) χ ((σ.take (p + 1 + 1)).map p1)))
          (ψ ((σ.drop (p + 1)).map p2))
    rw [hφ]
  rw [e, cross_add_l, cross_cobd_l K p1 p2 p q χ ψ hψ]

theorem cross_class_r (p q : Nat) (φ ψ ψ' χ : List Nat → R)
    (hψ : ∀ σ, ψ' σ = K.add (ψ σ) (cob K (q + 1) χ σ)) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero) (σ : List Nat) :
    cross K p1 p2 p φ ψ' σ
      = K.add (cross K p1 p2 p φ ψ σ) (K.mul (sg K p) (cob K (p + 1 + q) (cross K p1 p2 p φ χ) σ)) := by
  have e : cross K p1 p2 p φ ψ' σ = cross K p1 p2 p φ (cadd K ψ (cob K (q + 1) χ)) σ := by
    show K.mul (φ ((σ.take (p + 1)).map p1)) (ψ' ((σ.drop p).map p2))
      = K.mul (φ ((σ.take (p + 1)).map p1))
          (K.add (ψ ((σ.drop p).map p2)) (cob K (q + 1) χ ((σ.drop p).map p2)))
    rw [hψ]
  rw [e, cross_add_r, cross_cobd_r K p1 p2 p q φ χ hφ]

end LibCrossClass

#print axioms LibCrossClass.cross_class_l
#print axioms LibCrossClass.cross_class_r
