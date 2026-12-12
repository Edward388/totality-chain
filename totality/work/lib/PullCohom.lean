/-
  lib/PullCohom.lean — T46 shared library: pull-back along vertex maps is a functor on simplicial cohomology
  (agent1 SC S4; lib/SimpCochainMap).
    map_comp', map_id'   List.map (g ∘ f) = map g ∘ map f, map id = id (by induction)
    pull_cocycle         δφ = 0 ⇒ δ(f^*φ) = 0
    pull_cobd            f^*(δχ) = δ(f^*χ)        (coboundaries go to coboundaries)
    pull_comp, pull_id   (g ∘ f)^* = f^* g^*,  id^* = id
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCochainMap

namespace LibPullCohom
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibSimpCochainMap

theorem map_comp' (f g : Nat → Nat) : ∀ σ : List Nat, σ.map (fun x => g (f x)) = (σ.map f).map g
  | [] => rfl
  | x :: l => congrArg (g (f x) :: ·) (map_comp' f g l)

theorem map_id' : ∀ σ : List Nat, σ.map (fun x => x) = σ
  | [] => rfl
  | x :: l => congrArg (x :: ·) (map_id' l)

variable {R : Type} (K : CRing R)

theorem pull_cocycle (f : Nat → Nat) (n : Nat) (φ : List Nat → R) (hφ : ∀ σ, cob K n φ σ = K.zero) (σ : List Nat) :
    cob K n (pull f φ) σ = K.zero := by
  rw [← pull_cob]; exact hφ _

theorem pull_cobd (f : Nat → Nat) (n : Nat) (χ : List Nat → R) (σ : List Nat) :
    pull f (cob K n χ) σ = cob K n (pull f χ) σ := pull_cob K f n χ σ

theorem pull_comp (f g : Nat → Nat) (φ : List Nat → R) (σ : List Nat) :
    pull (fun x => g (f x)) φ σ = pull f (pull g φ) σ := by
  show φ (σ.map (fun x => g (f x))) = φ ((σ.map f).map g)
  rw [map_comp']

theorem pull_id (φ : List Nat → R) (σ : List Nat) : pull (fun x => x) φ σ = φ σ := by
  show φ (σ.map (fun x => x)) = φ σ
  rw [map_id']

end LibPullCohom

#print axioms LibPullCohom.map_comp'
#print axioms LibPullCohom.pull_cocycle
#print axioms LibPullCohom.pull_cobd
#print axioms LibPullCohom.pull_comp
#print axioms LibPullCohom.pull_id
