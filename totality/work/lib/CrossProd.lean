/-
  lib/CrossProd.lean — T46 shared library: the cross product of simplicial cochains (agent1 SC S4e, Künneth).
  Vertices of X × Y are coded by natural numbers with projections p1, p2 : ℕ → ℕ; φ × ψ := p1^*φ ∪_p p2^*ψ.
    cross_leibniz    δ(φ × ψ) = δφ × ψ + (−1)^p φ × δψ
    cross_cocycle    cocycles ⇒ φ × ψ cocycle
    cross_cobd_l/r   a coboundary on either side gives a coboundary
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PullCohom
import lib.CupCohom

namespace LibCrossProd
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCochainMap LibPullCohom LibCupCohom

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

def cross (p : Nat) (φ ψ : List Nat → R) : List Nat → R := cup K p (pull p1 φ) (pull p2 ψ)

theorem cob_ext (n : Nat) {a b : List Nat → R} (h : ∀ σ, a σ = b σ) (σ : List Nat) : cob K n a σ = cob K n b σ :=
  sum_ext (toSemi K) _ _ (fun i => by show K.mul (sg K i) (a (del σ i)) = K.mul (sg K i) (b (del σ i)); rw [h]) _

theorem cross_leibniz (p q : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    cob K (p + 1 + q) (cross K p1 p2 p φ ψ) σ
      = K.add (cross K p1 p2 (p + 1) (cob K (p + 1) φ) ψ σ) (K.mul (sg K p) (cross K p1 p2 p φ (cob K (q + 1) ψ) σ)) := by
  show cob K (p + 1 + q) (cup K p (pull p1 φ) (pull p2 ψ)) σ = _
  rw [leibniz]
  show K.add (K.mul (cob K (p + 1) (pull p1 φ) (σ.take (p + 1 + 1))) (pull p2 ψ (σ.drop (p + 1))))
      (K.mul (sg K p) (K.mul (pull p1 φ (σ.take (p + 1))) (cob K (q + 1) (pull p2 ψ) (σ.drop p))))
    = K.add (K.mul (pull p1 (cob K (p + 1) φ) (σ.take (p + 1 + 1))) (pull p2 ψ (σ.drop (p + 1))))
      (K.mul (sg K p) (K.mul (pull p1 φ (σ.take (p + 1))) (pull p2 (cob K (q + 1) ψ) (σ.drop p))))
  rw [pull_cob, pull_cob]

theorem cross_cocycle (p q : Nat) (φ ψ : List Nat → R) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero)
    (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (σ : List Nat) : cob K (p + 1 + q) (cross K p1 p2 p φ ψ) σ = K.zero :=
  cup_cocycle K p q _ _ (pull_cocycle K p1 (p + 1) φ hφ) (pull_cocycle K p2 (q + 1) ψ hψ) σ

theorem cross_cobd_r (p q : Nat) (φ χ : List Nat → R) (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero) (σ : List Nat) :
    cross K p1 p2 p φ (cob K (q + 1) χ) σ = K.mul (sg K p) (cob K (p + 1 + q) (cross K p1 p2 p φ χ) σ) := by
  show cup K p (pull p1 φ) (pull p2 (cob K (q + 1) χ)) σ = K.mul (sg K p) (cob K (p + 1 + q) (cup K p (pull p1 φ) (pull p2 χ)) σ)
  rw [← cup_cobd_r K p q (pull p1 φ) (pull p2 χ) (pull_cocycle K p1 (p + 1) φ hφ) σ]
  show K.mul (pull p1 φ (σ.take (p + 1))) (pull p2 (cob K (q + 1) χ) (σ.drop p))
    = K.mul (pull p1 φ (σ.take (p + 1))) (cob K (q + 1) (pull p2 χ) (σ.drop p))
  rw [pull_cob]

theorem cross_cobd_l (p q : Nat) (χ ψ : List Nat → R) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero) (σ : List Nat) :
    cross K p1 p2 (p + 1) (cob K (p + 1) χ) ψ σ = cob K (p + 1 + q) (cross K p1 p2 p χ ψ) σ := by
  show cup K (p + 1) (pull p1 (cob K (p + 1) χ)) (pull p2 ψ) σ = cob K (p + 1 + q) (cup K p (pull p1 χ) (pull p2 ψ)) σ
  rw [← cup_cobd_l K p q (pull p1 χ) (pull p2 ψ) (pull_cocycle K p2 (q + 1) ψ hψ) σ]
  show K.mul (pull p1 (cob K (p + 1) χ) (σ.take (p + 1 + 1))) (pull p2 ψ (σ.drop (p + 1)))
    = K.mul (cob K (p + 1) (pull p1 χ) (σ.take (p + 1 + 1))) (pull p2 ψ (σ.drop (p + 1)))
  rw [pull_cob]

end LibCrossProd

#print axioms LibCrossProd.cross_leibniz
#print axioms LibCrossProd.cross_cocycle
#print axioms LibCrossProd.cross_cobd_r
#print axioms LibCrossProd.cross_cobd_l
