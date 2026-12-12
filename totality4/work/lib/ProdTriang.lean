/-
  lib/ProdTriang.lean — T46 shared library: the simplices of the product triangulation form a subcomplex
  (agent1 SC S4e, product triangulation). Grid paths GT A B τ (lib/GridCarrier) are closed under faces and
  under taking sublists, so the carrier Car σ is a simplicial complex; its top simplices include all shuffle walks.
    gt_del     GT A B τ → GT A B (d_i τ)
    gt_sub     GT A B τ → Sub τ' τ → GT A B τ'
    car_del    Car σ τ → Car σ (d_i τ)
    car_walk   every shuffle walk of (p1 σ, p2 σ) is in Car σ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridCarrier

namespace LibProdTriang
open LibAWEZ LibGridCarrier SimpCob

variable (pr : Nat → Nat → Nat)

theorem gt_del : ∀ {A B τ : List Nat}, GT pr A B τ → ∀ i, GT pr A B (del τ i)
  | _, _, _, GT.nil A B, _ => GT.nil A B
  | _, _, _, GT.here x A y B τ g, 0 => g
  | _, _, _, GT.here x A y B τ g, i + 1 => GT.here x A y B (del τ i) (gt_del g i)
  | _, _, _, GT.dropA x A B τ g, i => GT.dropA x A B (del τ i) (gt_del g i)
  | _, _, _, GT.dropB A y B τ g, i => GT.dropB A y B (del τ i) (gt_del g i)

theorem gt_sub : ∀ {A B τ : List Nat}, GT pr A B τ → ∀ {τ' : List Nat}, Sub τ' τ → GT pr A B τ'
  | _, _, _, GT.nil A B, _, Sub.nil _ => GT.nil A B
  | _, _, _, GT.here _ _ _ _ _ _, _, Sub.nil _ => GT.nil _ _
  | _, _, _, GT.here x A y B τ g, _, Sub.cons _ hs => GT.here x A y B _ (gt_sub g hs)
  | _, _, _, GT.here _ _ _ _ _ g, _, Sub.skip _ hs => gt_sub g hs
  | _, _, _, GT.dropA x A B τ g, _, hs => GT.dropA x A B _ (gt_sub g hs)
  | _, _, _, GT.dropB A y B τ g, _, hs => GT.dropB A y B _ (gt_sub g hs)

variable (p1 p2 : Nat → Nat)

theorem car_del (σ τ : List Nat) (h : Car pr p1 p2 σ τ) (i : Nat) : Car pr p1 p2 σ (del τ i) :=
  gt_del pr h i

theorem car_walk (σ : List Nat) (w : List Bool) : Car pr p1 p2 σ (walk pr (σ.map p1) (σ.map p2) w) :=
  walk_gt pr _ _ w

end LibProdTriang

#print axioms LibProdTriang.gt_del
#print axioms LibProdTriang.gt_sub
#print axioms LibProdTriang.car_del
#print axioms LibProdTriang.car_walk
