/-
  lib/CrossUnit.lean — T46 shared library: units for the cross product (agent1 SC S4e).
  With 1 the constant 0-cochain one0:
    one0_cocycle   δ1 = 0
    unit_cross     1 × ψ = p2^*ψ
    cross_unit     φ × 1 = p1^*φ on p-simplices
    cross_split    φ × ψ = (φ × 1) ∪ (1 × ψ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossProd

namespace LibCrossUnit
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibCrossProd

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

theorem one0_cocycle (σ : List Nat) : cob K 1 (one0 K) σ = K.zero := by
  show K.add (K.mul K.one K.one) (K.add (K.mul (K.neg K.one) K.one) K.zero) = K.zero
  lib_ring

theorem unit_cross (ψ : List Nat → R) (σ : List Nat) : cross K p1 p2 0 (one0 K) ψ σ = pull p2 ψ σ := by
  show K.mul K.one (ψ (σ.map p2)) = ψ (σ.map p2)
  lib_ring

theorem take_all : ∀ (k : Nat) (l : List Nat), l.length = k → l.take k = l
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | k + 1, x :: l, h => congrArg (List.cons x) (take_all k l (Nat.succ.inj h))

theorem cross_unit (p : Nat) (φ : List Nat → R) (σ : List Nat) (hσ : σ.length = p + 1) :
    cross K p1 p2 p φ (one0 K) σ = pull p1 φ σ := by
  show K.mul (φ ((σ.take (p + 1)).map p1)) K.one = φ (σ.map p1)
  rw [take_all (p + 1) σ hσ]
  lib_ring

/-- **φ × ψ = (φ × 1) ∪ (1 × ψ).** -/
theorem cross_split (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    cup K p (cross K p1 p2 p φ (one0 K)) (cross K p1 p2 0 (one0 K) ψ) σ = cross K p1 p2 p φ ψ σ := by
  show K.mul (K.mul (φ (((σ.take (p + 1)).take (p + 1)).map p1)) K.one) (K.mul K.one (ψ ((σ.drop p).map p2)))
    = K.mul (φ ((σ.take (p + 1)).map p1)) (ψ ((σ.drop p).map p2))
  have e : (σ.take (p + 1)).take (p + 1) = σ.take (p + 1) := by
    have h := take_take' 0 (p + 1) σ
    rw [Nat.zero_add] at h; exact h
  rw [e]
  lib_ring

end LibCrossUnit

#print axioms LibCrossUnit.one0_cocycle
#print axioms LibCrossUnit.unit_cross
#print axioms LibCrossUnit.take_all
#print axioms LibCrossUnit.cross_unit
#print axioms LibCrossUnit.cross_split
