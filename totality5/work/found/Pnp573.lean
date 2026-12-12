/-
  T330 piece 573. found/Pnp573 -- the full query tree of a canonical branch is good (route W,
  algorithmic side: the queries of Pnp572.procQ are of free variables, so the grafting lemmas of
  Pnp423-Pnp431 apply).

  FreeL rho vs says the variables vs are distinct and free under rho. An NF path has free distinct
  variables (nf_freeL); then the complete tree on them queries only free variables along every path
  (full_good: Good rho (full vs)). A longest branch of a good tree is NF (lpath_nf), so the tree
  that queries all variables of a longest branch of the canonical tree of D under rho is good
  (lpath_full_good).
    * FreeL; beq_ne, upd_ne, upd_self, nf_freeL, full_good, lpath_nf, lpath_full_good.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp572
import found.Pnp448
import found.Pnp563

namespace Found.Pnp573

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Follows)
open Found.Pnp343 (NF Good ct_good)
open Found.Pnp364 (fsts)
open Found.Pnp448 (DistL)
open Found.Pnp571 (lpath lpath_follows)
open Found.Pnp572 (full)

/-- The variables vs are distinct and free under rho. -/
def FreeL (rho : Nat -> Option Bool) (vs : List Nat) : Prop :=
  (forall v, v ∈ vs -> rho v = none) /\ DistL vs

theorem beq_ne (w v : Nat) (h : w = v -> False) : Nat.beq w v = false := by
  cases e : Nat.beq w v with
  | false => rfl
  | true => exact False.elim (h (Found.Pnp563.beq_eq' w v e))

theorem upd_ne (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (w : Nat) (h : w = v -> False) :
    upd rho v b w = rho w := by
  show (match Nat.beq w v with
    | true => some b
    | false => rho w) = rho w
  rw [beq_ne w v h]

theorem upd_self (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : upd rho v b v = some b := by
  show (match Nat.beq v v with
    | true => some b
    | false => rho v) = some b
  rw [Found.Pnp10.beq_refl v]

theorem nf_freeL : forall (rho : Nat -> Option Bool) (q : List (Nat × Bool)), NF rho q -> FreeL rho (fsts q)
  | _, [], _ => ⟨fun _ h => (nomatch h), True.intro⟩
  | rho, (v, b) :: q, h => by
    obtain ⟨hv, hq⟩ := h
    have ih := nf_freeL (upd rho v b) q hq
    have hne : forall w, w ∈ fsts q -> w = v -> False := fun w hw ew => by
      have h1 := ih.1 w hw
      rw [ew, upd_self] at h1
      cases h1
    refine ⟨fun w hw => ?_, hne, ih.2⟩
    cases hw with
    | head => exact hv
    | tail _ hw' =>
      have h1 := ih.1 w hw'
      rw [upd_ne rho v b w (hne w hw')] at h1
      exact h1

theorem full_good : forall (vs : List Nat) (rho : Nat -> Option Bool), FreeL rho vs -> Good rho (full vs)
  | [], _, _ => fun p T' hf => by
    cases p with
    | nil => exact True.intro
    | cons _ _ => exact nomatch hf
  | v :: vs, rho, h => fun p T' hf => by
    cases p with
    | nil => exact True.intro
    | cons y p' =>
      obtain ⟨w, b⟩ := y
      obtain ⟨ew, hf'⟩ := hf
      have hv : rho v = none := h.1 v (List.Mem.head vs)
      have hd : (forall u, u ∈ vs -> u = v -> False) /\ DistL vs := h.2
      have hF : FreeL (upd rho v b) vs := by
        refine ⟨fun u hu => ?_, hd.2⟩
        rw [upd_ne rho v b u (hd.1 u hu)]
        exact h.1 u (List.Mem.tail v hu)
      have hp : NF (upd rho v b) p' := by
        cases b with
        | true => exact full_good vs (upd rho v true) hF p' T' hf'
        | false => exact full_good vs (upd rho v false) hF p' T' hf'
      rw [ew]
      exact ⟨hv, hp⟩

theorem lpath_nf (rho : Nat -> Option Bool) (T : DT) (h : Good rho T) : NF rho (lpath T) := by
  obtain ⟨c, hc⟩ := lpath_follows T
  exact h (lpath T) (.leaf c) hc

theorem lpath_full_good (D : DNF) (rho : Nat -> Option Bool) :
    Good rho (full (fsts (lpath (ct D rho)))) :=
  full_good _ rho (nf_freeL rho _ (lpath_nf rho (ct D rho) (ct_good D rho)))

end Found.Pnp573

#print axioms Found.Pnp573.beq_ne
#print axioms Found.Pnp573.upd_ne
#print axioms Found.Pnp573.upd_self
#print axioms Found.Pnp573.nf_freeL
#print axioms Found.Pnp573.full_good
#print axioms Found.Pnp573.lpath_nf
#print axioms Found.Pnp573.lpath_full_good
