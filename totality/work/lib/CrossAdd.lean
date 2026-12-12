/-
  lib/CrossAdd.lean — T46 shared library: bilinearity of the cross product of simplicial cochains (agent1 SC S4e).
    cross_add_l   (φ + φ') × ψ = φ × ψ + φ' × ψ
    cross_add_r   φ × (ψ + ψ') = φ × ψ + φ × ψ'
    cross_smul_l  (c φ) × ψ = c (φ × ψ)
    cross_smul_r  φ × (c ψ) = c (φ × ψ)
    cross_neg_l   (−φ) × ψ = −(φ × ψ)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.CrossProd

namespace LibCrossAdd
open DetChain SimpCup LibSimpCochainMap LibCrossProd

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

/-- Pointwise sum, scalar multiple and negative of cochains. -/
def cadd (φ φ' : List Nat → R) : List Nat → R := fun σ => K.add (φ σ) (φ' σ)
def csmul (c : R) (φ : List Nat → R) : List Nat → R := fun σ => K.mul c (φ σ)
def cneg (φ : List Nat → R) : List Nat → R := fun σ => K.neg (φ σ)

theorem cross_add_l (p : Nat) (φ φ' ψ : List Nat → R) (σ : List Nat) :
    cross K p1 p2 p (cadd K φ φ') ψ σ = K.add (cross K p1 p2 p φ ψ σ) (cross K p1 p2 p φ' ψ σ) := by
  show K.mul (K.add (φ ((σ.take (p + 1)).map p1)) (φ' ((σ.take (p + 1)).map p1))) (ψ ((σ.drop p).map p2))
    = K.add (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
        (K.mul (φ' ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
  lib_ring

theorem cross_add_r (p : Nat) (φ ψ ψ' : List Nat → R) (σ : List Nat) :
    cross K p1 p2 p φ (cadd K ψ ψ') σ = K.add (cross K p1 p2 p φ ψ σ) (cross K p1 p2 p φ ψ' σ) := by
  show K.mul (φ ((σ.take (p + 1)).map p1)) (K.add (ψ ((σ.drop p).map p2)) (ψ' ((σ.drop p).map p2)))
    = K.add (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
        (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ' ((σ.drop p).map p2)))
  lib_ring

theorem cross_smul_l (p : Nat) (c : R) (φ ψ : List Nat → R) (σ : List Nat) :
    cross K p1 p2 p (csmul K c φ) ψ σ = K.mul c (cross K p1 p2 p φ ψ σ) := by
  show K.mul (K.mul c (φ ((σ.take (p + 1)).map p1))) (ψ ((σ.drop p).map p2))
    = K.mul c (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
  lib_ring

theorem cross_smul_r (p : Nat) (c : R) (φ ψ : List Nat → R) (σ : List Nat) :
    cross K p1 p2 p φ (csmul K c ψ) σ = K.mul c (cross K p1 p2 p φ ψ σ) := by
  show K.mul (φ ((σ.take (p + 1)).map p1)) (K.mul c (ψ ((σ.drop p).map p2)))
    = K.mul c (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
  lib_ring

theorem cross_neg_l (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    cross K p1 p2 p (cneg K φ) ψ σ = K.neg (cross K p1 p2 p φ ψ σ) := by
  show K.mul (K.neg (φ ((σ.take (p + 1)).map p1))) (ψ ((σ.drop p).map p2))
    = K.neg (K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2)))
  lib_ring

end LibCrossAdd

#print axioms LibCrossAdd.cross_add_l
#print axioms LibCrossAdd.cross_add_r
#print axioms LibCrossAdd.cross_smul_l
#print axioms LibCrossAdd.cross_smul_r
#print axioms LibCrossAdd.cross_neg_l
