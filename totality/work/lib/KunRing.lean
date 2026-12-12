/-
  lib/KunRing.lean — T46 shared library: the Alexander–Whitney map is multiplicative on decomposable tensor cocycles
  (agent1 SC S4e, ring structure of Künneth). sF P φ ψ is the family with the single entry φ ⊗ ψ in bidegree (P, ·).
    beq_false, aw_single   AW^*(φ ⊗ ψ) = φ × ψ
    kun_ring               AW^*(φ ⊗ ψ) ∪ AW^*(φ' ⊗ ψ') = (−1)^(q p') AW^*((φ ∪ φ') ⊗ (ψ ∪ ψ')) + δ(…)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CrossCup
import lib.EZAWGen

namespace LibKunRing
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibCrossProd LibAWCob LibEZAWGen LibCrossCup SimpCup1

theorem beq_false : ∀ (p P : Nat), p ≠ P → Nat.beq p P = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | p + 1, P + 1, h => beq_false p P (fun e => h (congrArg Nat.succ e))

theorem beq_self : ∀ P : Nat, Nat.beq P P = true
  | 0 => rfl
  | P + 1 => beq_self P

variable {R : Type} (K : CRing R) (p1 p2 : Nat → Nat)

/-- the family with the single entry φ ⊗ ψ in first degree P. -/
def sF (P : Nat) (φ ψ : List Nat → R) (p _q : Nat) (a b : List Nat) : R :=
  cond (Nat.beq p P) (K.mul (φ a) (ψ b)) K.zero

/-- **AW^*(φ ⊗ ψ) = φ × ψ.** -/
theorem aw_single (P Q : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    awG K p1 p2 (P + Q) (sF K P φ ψ) σ = cross K p1 p2 P φ ψ σ := by
  refine (sum_pairs_one K (P + Q) P Q _ rfl (fun p q _ hne => by
    show cond (Nat.beq p P) _ K.zero = K.zero
    rw [beq_false p P hne]; rfl)).trans ?_
  show cond (Nat.beq P P) (K.mul (φ ((σ.take (P + 1)).map p1)) (ψ ((σ.drop P).map p2))) K.zero
    = K.mul (φ ((σ.take (P + 1)).map p1)) (ψ ((σ.drop P).map p2))
  rw [beq_self P]; rfl

/-- **AW^* is multiplicative on decomposable tensor cocycles, up to sign and a coboundary.** -/
theorem kun_ring (p q p' q' n : Nat) (hn : q + p' = n + 1) (φ ψ φ' ψ' : List Nat → R)
    (hφ : ∀ σ, cob K (p + 1) φ σ = K.zero) (hψ : ∀ σ, cob K (q + 1) ψ σ = K.zero)
    (hφ' : ∀ σ, cob K (p' + 1) φ' σ = K.zero) (hψ' : ∀ σ, cob K (q' + 1) ψ' σ = K.zero)
    (σ : List Nat) (hσ : p + (q + p' + 1) ≤ σ.length) :
    cup K (q + p) (awG K p1 p2 (p + q) (sF K p φ ψ)) (awG K p1 p2 (p' + q') (sF K p' φ' ψ')) σ
      = K.add (K.mul (sg K (q * p')) (awG K p1 p2 ((p' + p) + (q' + q)) (sF K (p' + p) (cup K p φ φ') (cup K q ψ ψ')) σ))
          (K.mul (sg K (q + p' + 1)) (K.mul (sg K p) (cob K (p + 1 + (n + q'))
            (cup K p (pull p1 φ) (cup K n (cup1 K q p' (pull p2 ψ) (pull p1 φ')) (pull p2 ψ'))) σ))) := by
  rw [aw_single K p1 p2 (p' + p) (q' + q) _ _ σ]
  rw [← cross_cup K p1 p2 p q p' q' n hn φ ψ φ' ψ' hφ hψ hφ' hψ' σ hσ]
  exact cup_ext K (q + p) (fun ρ => aw_single K p1 p2 p q φ ψ ρ) (fun ρ => aw_single K p1 p2 p' q' φ' ψ' ρ) σ

end LibKunRing

#print axioms LibKunRing.beq_false
#print axioms LibKunRing.beq_self
#print axioms LibKunRing.aw_single
#print axioms LibKunRing.kun_ring
