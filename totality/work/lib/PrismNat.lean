/-
  lib/PrismNat.lean — T46 shared library: naturality of the prism operator (agent1 SC S4, homotopy invariance).
    prism_pre     prism_(f∘h, g∘h) σ i = prism_(f,g) (h σ) i
    P_pre         P_(f∘h, g∘h) φ = h^* (P_(f,g) φ)
    prism_post    prism_(k∘f, k∘g) σ i = k (prism_(f,g) σ i)
    P_post        P_(k∘f, k∘g) φ = P_(f,g) (k^* φ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Prism
import lib.PullCohom

namespace LibPrismNat
open DetChain LibSum SimpCup SimpCob LibSimpCochainMap LibPullCohom LibPrism

variable {R : Type} (K : CRing R)

theorem map_app' (k : Nat → Nat) : ∀ A B : List Nat, (A ++ B).map k = A.map k ++ B.map k
  | [], _ => rfl
  | x :: A, B => congrArg (k x :: ·) (map_app' k A B)

theorem prism_pre (f g h : Nat → Nat) (σ : List Nat) (i : Nat) :
    prism (fun x => f (h x)) (fun x => g (h x)) σ i = prism f g (σ.map h) i := by
  show (σ.take (i + 1)).map (fun x => f (h x)) ++ (σ.drop i).map (fun x => g (h x))
    = ((σ.map h).take (i + 1)).map f ++ ((σ.map h).drop i).map g
  rw [take_map, drop_map, map_comp' h f (σ.take (i + 1)), map_comp' h g (σ.drop i)]

theorem P_pre (f g h : Nat → Nat) (N : Nat) (φ : List Nat → R) (σ : List Nat) :
    P K (fun x => f (h x)) (fun x => g (h x)) N φ σ = pull h (P K f g N φ) σ :=
  sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (φ (prism (fun x => f (h x)) (fun x => g (h x)) σ i))
      = K.mul (sg K i) (φ (prism f g (σ.map h) i))
    rw [prism_pre]) _

theorem prism_post (f g k : Nat → Nat) (σ : List Nat) (i : Nat) :
    prism (fun x => k (f x)) (fun x => k (g x)) σ i = (prism f g σ i).map k := by
  show (σ.take (i + 1)).map (fun x => k (f x)) ++ (σ.drop i).map (fun x => k (g x))
    = ((σ.take (i + 1)).map f ++ (σ.drop i).map g).map k
  rw [map_app', map_comp' f k (σ.take (i + 1)), map_comp' g k (σ.drop i)]

theorem P_post (f g k : Nat → Nat) (N : Nat) (φ : List Nat → R) (σ : List Nat) :
    P K (fun x => k (f x)) (fun x => k (g x)) N φ σ = P K f g N (pull k φ) σ :=
  sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K i) (φ (prism (fun x => k (f x)) (fun x => k (g x)) σ i))
      = K.mul (sg K i) (φ ((prism f g σ i).map k))
    rw [prism_post]) _

end LibPrismNat

#print axioms LibPrismNat.map_app'
#print axioms LibPrismNat.prism_pre
#print axioms LibPrismNat.P_pre
#print axioms LibPrismNat.prism_post
#print axioms LibPrismNat.P_post
