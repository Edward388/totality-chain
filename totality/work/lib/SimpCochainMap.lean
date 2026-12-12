/-
  lib/SimpCochainMap.lean — T46 shared library: simplicial maps on ordered simplicial cochains (agent1 SC S4:
  functoriality of the Betti cohomology). A vertex map f : ℕ → ℕ acts on simplices by List.map f;
  pull-back (f^*φ)(σ) = φ(f σ), push-forward of chains f_*γ = Σ c (f σ).
    del_map, take_map, drop_map     faces, front and back faces commute with f
    pull_cob                        f^*(δφ) = δ(f^*φ)
    pull_cup                        f^*(φ ∪_p ψ) = f^*φ ∪_p f^*ψ
    ev_push                         ⟨f^*φ, γ⟩ = ⟨φ, f_*γ⟩
    push_bd                         ⟨φ, f_*(∂γ)⟩ = ⟨φ, ∂(f_*γ)⟩
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SimpCap

namespace LibSimpCochainMap
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap

theorem del_map (f : Nat → Nat) : ∀ (σ : List Nat) (i : Nat), del (σ.map f) i = (del σ i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | x :: l, i + 1 => by
    show f x :: del (l.map f) i = f x :: (del l i).map f
    rw [del_map f l i]

theorem take_map (f : Nat → Nat) : ∀ (k : Nat) (σ : List Nat), (σ.map f).take k = (σ.take k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: l => by
    show f x :: (l.map f).take k = f x :: (l.take k).map f
    rw [take_map f k l]

theorem drop_map (f : Nat → Nat) : ∀ (k : Nat) (σ : List Nat), (σ.map f).drop k = (σ.drop k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: l => drop_map f k l

variable {R : Type} (K : CRing R)

def pull (f : Nat → Nat) (φ : List Nat → R) : List Nat → R := fun σ => φ (σ.map f)

def push (f : Nat → Nat) (γ : Chn R) : Chn R := γ.map (fun e => (e.1.map f, e.2))

theorem pull_cob (f : Nat → Nat) (n : Nat) (φ : List Nat → R) (σ : List Nat) :
    pull f (cob K n φ) σ = cob K n (pull f φ) σ :=
  sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (φ (del (σ.map f) i)) = K.mul (sg K i) (φ ((del σ i).map f))
    rw [del_map]) _

theorem pull_cup (f : Nat → Nat) (p : Nat) (φ ψ : List Nat → R) (σ : List Nat) :
    pull f (cup K p φ ψ) σ = cup K p (pull f φ) (pull f ψ) σ := by
  show K.mul (φ ((σ.map f).take (p + 1))) (ψ ((σ.map f).drop p))
    = K.mul (φ ((σ.take (p + 1)).map f)) (ψ ((σ.drop p).map f))
  rw [take_map, drop_map]

theorem ev_push (f : Nat → Nat) (φ : List Nat → R) : ∀ γ : Chn R, ev K (pull f φ) γ = ev K φ (push f γ)
  | [] => rfl
  | e :: γ => by
    show K.add (K.mul e.2 (φ (e.1.map f))) (ev K (pull f φ) γ) = K.add (K.mul e.2 (φ (e.1.map f))) (ev K φ (push f γ))
    rw [ev_push f φ γ]

theorem push_bd (f : Nat → Nat) (n : Nat) (φ : List Nat → R) (γ : Chn R) :
    ev K φ (push f (bdc K n γ)) = ev K φ (bdc K n (push f γ)) := by
  rw [← ev_push, ev_bd, ev_bd, ← ev_push]
  exact (ev_ext K (fun σ => pull_cob K f n φ σ) γ).symm

end LibSimpCochainMap

#print axioms LibSimpCochainMap.del_map
#print axioms LibSimpCochainMap.take_map
#print axioms LibSimpCochainMap.drop_map
#print axioms LibSimpCochainMap.pull_cob
#print axioms LibSimpCochainMap.pull_cup
#print axioms LibSimpCochainMap.ev_push
#print axioms LibSimpCochainMap.push_bd
