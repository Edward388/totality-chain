/-
  lib/CupCohom.lean — T46 shared library: the Alexander–Whitney cup product on cohomology classes
  (agent1 SC S4b–S4c; agent1 lang/SimpCob.leibniz, lib/SimpCobCob).
    cup_cocycle     δφ = 0, δψ = 0 ⇒ δ(φ ∪_p ψ) = 0
    cup_cobd_r      δφ = 0 ⇒ φ ∪_p δχ = (−1)^p δ(φ ∪_p χ)
    cup_cobd_l      δψ = 0 ⇒ δχ ∪_(p+1) ψ = δ(χ ∪_p ψ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCobCob
import lib.CapCohom

namespace LibCupCohom
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCobCob

variable {R : Type} (K : CRing R)

theorem cup_cocycle (p q : Nat) (φ ψ : List Nat → R) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero)
    (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (σ : List Nat) : cob K (p + 1 + q) (cup K p φ ψ) σ = K.zero := by
  rw [leibniz]
  show K.add (K.mul (cob K (p + 1) φ (σ.take (p + 1 + 1))) (ψ (σ.drop (p + 1))))
    (K.mul (sg K p) (K.mul (φ (σ.take (p + 1))) (cob K (q + 1) ψ (σ.drop p)))) = K.zero
  rw [hφ, hψ]; lib_ring

theorem cup_cobd_r (p q : Nat) (φ χ : List Nat → R) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero) (σ : List Nat) :
    cup K p φ (cob K (q + 1) χ) σ = K.mul (sg K p) (cob K (p + 1 + q) (cup K p φ χ) σ) := by
  rw [leibniz]
  show K.mul (φ (σ.take (p + 1))) (cob K (q + 1) χ (σ.drop p))
    = K.mul (sg K p) (K.add (K.mul (cob K (p + 1) φ (σ.take (p + 1 + 1))) (χ (σ.drop (p + 1))))
      (K.mul (sg K p) (K.mul (φ (σ.take (p + 1))) (cob K (q + 1) χ (σ.drop p)))))
  rw [hφ]
  have s2 : K.mul (sg K p) (sg K p) = K.one := LibCapCohom.sg_sq K p
  calc K.mul (φ (σ.take (p + 1))) (cob K (q + 1) χ (σ.drop p))
        = K.mul (K.mul (sg K p) (sg K p)) (K.mul (φ (σ.take (p + 1))) (cob K (q + 1) χ (σ.drop p))) := by
          rw [s2]; lib_ring
    _ = _ := by lib_ring

theorem cup_cobd_l (p q : Nat) (χ ψ : List Nat → R) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (σ : List Nat) :
    cup K (p + 1) (cob K (p + 1) χ) ψ σ = cob K (p + 1 + q) (cup K p χ ψ) σ := by
  rw [leibniz]
  show K.mul (cob K (p + 1) χ (σ.take (p + 1 + 1))) (ψ (σ.drop (p + 1)))
    = K.add (K.mul (cob K (p + 1) χ (σ.take (p + 1 + 1))) (ψ (σ.drop (p + 1))))
      (K.mul (sg K p) (K.mul (χ (σ.take (p + 1))) (cob K (q + 1) ψ (σ.drop p))))
  rw [hψ]; lib_ring

end LibCupCohom

#print axioms LibCupCohom.cup_cocycle
#print axioms LibCupCohom.cup_cobd_r
#print axioms LibCupCohom.cup_cobd_l
