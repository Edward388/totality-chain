/-
  T330 piece 552. found/Pnp552 -- counting on the adaptive partial tree (route W, algorithmic
  side: the regions of Pnp551 are partial cubes, so the satisfying completions are read off the
  tree).

  The adaptive partial tree of DNFs on the variables below n, ended by trees on those variables,
  has its variables below n (vars_seqK). If the end tree h sigma computes P wherever every D_i is
  computed by a tree of height at most k, then by Pnp551.seqK_eval and Pnp422.dt_count
      dtCnt n (seqK h k Ds rho) rho = cmp P n rho                      (seqK_count).
    * vars_seqK, seqK_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp551
import found.Pnp506

namespace Found.Pnp552

open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext Resp cmp)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT evalDT ct vs)
open Found.Pnp391 (ct_in)
open Found.Pnp422 (VarsDT dtCnt dt_count ht)
open Found.Pnp423 (vars_graft)
open Found.Pnp426 (cons_of_ext)
open Found.Pnp506 (vars_of_pathV cons_ext_self)
open Found.Pnp551 (stepK seqK SmallL seqK_eval)

theorem vars_seqK (n : Nat) (h : (Nat -> Option Bool) -> DT) (hh : forall s, VarsDT n (h s)) (k : Nat) :
    forall Ds : List DNF, (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) ->
      forall rho : Nat -> Option Bool, VarsDT n (seqK h k Ds rho)
  | [], _, rho => hh rho
  | D :: Ds, hD, rho => by
    show VarsDT n (stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho) (Found.Pnp423.graft (seqK h k Ds) (ct D rho) rho))
    cases Nat.ble (ht (ct D rho)) k with
    | true => exact vars_seqK n h hh k Ds (fun D' hD' => hD D' (List.Mem.tail _ hD')) rho
    | false =>
      exact vars_graft (seqK h k Ds) n (ct D rho) rho
        (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head _)) rho))
        (fun s _ => vars_seqK n h hh k Ds (fun D' hD' => hD D' (List.Mem.tail _ hD')) s)

/-- The satisfying completions of rho read off the adaptive partial tree. -/
theorem seqK_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (h : (Nat -> Option Bool) -> DT)
    (hh : forall s, VarsDT n (h s)) (k : Nat) (Ds : List DNF)
    (hD : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (rho : Nat -> Option Bool)
    (H : forall sigma, Ext rho sigma -> SmallL k Ds sigma -> forall a, Cons a sigma -> evalDT a (h sigma) = P a) :
    dtCnt n (seqK h k Ds rho) rho = cmp P n rho :=
  dt_count P hP n _ rho (vars_seqK n h hh k Ds hD rho)
    (fun r hr => (seqK_eval P h k Ds rho H (ext r) (cons_of_ext (ext r) rho r hr (cons_ext_self r))).symm)

end Found.Pnp552

#print axioms Found.Pnp552.vars_seqK
#print axioms Found.Pnp552.seqK_count
