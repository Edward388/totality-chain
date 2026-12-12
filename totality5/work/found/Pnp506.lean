/-
  T330 piece 506. found/Pnp506 -- the fast base: a circuit counted on the common canonical tree of
  its leaf DNFs (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; on
  every leaf of the canonical tree of the sequence of leaf DNFs the circuit is constant, so its
  satisfying completions are read off the tree).

  A tree whose paths query variables below n has its variables below n (vars_of_pathV), so the
  sequence tree of DNFs on the variables below n does too (vars_seq). With the leaf value
  leafF f sigma = evC (ext sigma) f, the sequence tree of lvD f computes f (by Pnp505.evC_det on
  the leaves, where every leaf DNF is constant), and Pnp422.dt_count gives the number of satisfying
  completions of rho (base_count):
      dtCnt n (seqT (leafF f) (lvD f) rho) rho = cmp (evC . f) n rho.
  The count takes one call per node of the tree.
    * leafF, vars_of_pathV, vars_seq, detL_mem, cons_ext_self, resp_evC, base_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp505
import found.Pnp426
import found.Pnp423
import found.Pnp422
import found.Pnp391

namespace Found.Pnp506

open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext Resp cmp)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT evalDT ct vs)
open Found.Pnp383 (LC evC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (evC_congr)
open Found.Pnp391 (InS PathV ct_in pnode)
open Found.Pnp422 (VarsDT dtCnt dt_count)
open Found.Pnp423 (vars_graft)
open Found.Pnp426 (Det DetL seqT seq_eval cons_of_ext)
open Found.Pnp505 (evC_det)

/-- The leaf of the sequence tree: the value of f on the default completion. -/
def leafF (f : LC) (sigma : Nat -> Option Bool) : DT := .leaf (evC (ext sigma) f)

theorem vars_of_pathV (n : Nat) : forall T : DT, PathV (fun x => x < n) T -> VarsDT n T
  | .leaf _, _ => True.intro
  | .node v l r, h =>
    And.intro (pnode _ v l r h).1
      (And.intro (vars_of_pathV n l (pnode _ v l r h).2.1) (vars_of_pathV n r (pnode _ v l r h).2.2))

theorem vars_seq (n : Nat) (h : (Nat -> Option Bool) -> DT) (hh : forall s, VarsDT n (h s)) :
    forall Ds : List DNF, (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) ->
      forall rho : Nat -> Option Bool, VarsDT n (seqT h Ds rho)
  | [], _, rho => hh rho
  | D :: Ds, hD, rho =>
    vars_graft (seqT h Ds) n (ct D rho) rho
      (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head _)) rho))
      (fun s _ => vars_seq n h hh Ds (fun D' hD' => hD D' (List.Mem.tail _ hD')) s)

theorem detL_mem : forall (Ds : List DNF) (sigma : Nat -> Option Bool), DetL Ds sigma ->
    forall D, D ∈ Ds -> Det D sigma
  | [], _, _, _, hD => nomatch hD
  | D :: Ds, s, h, E, hE => by
    cases Found.Pnp115.mem_cons_cases hE with
    | inl e => rw [e]; exact h.1
    | inr h' => exact detL_mem Ds s h.2 E h'

theorem cons_ext_self (r : Nat -> Option Bool) : Cons (ext r) r := fun w b h => by
  show (match r w with | some b => b | none => false) = b
  rw [h]

theorem resp_evC (f : LC) : Resp (fun a => evC a f) :=
  fun a a' h => evC_congr a a' f (fun _ _ _ _ u _ => h u)

/-- The fast base: the satisfying completions of rho read off the sequence tree. -/
theorem base_count (n : Nat) (f : LC) (hS : AllT (InS (fun x => x < n)) f) (rho : Nat -> Option Bool) :
    dtCnt n (seqT (leafF f) (lvD f) rho) rho = cmp (fun a => evC a f) n rho := by
  have H : forall sigma, Ext rho sigma -> DetL (lvD f) sigma -> forall a, Cons a sigma ->
      evalDT a (leafF f sigma) = evC a f :=
    fun sigma _ hd a hc => evC_det (ext sigma) a f
      (fun D hD => detL_mem _ _ hd D hD (ext sigma) a (cons_ext_self sigma) hc)
  exact dt_count (fun a => evC a f) (resp_evC f) n _ rho
    (vars_seq n (leafF f) (fun _ => True.intro) (lvD f) hS rho)
    (fun r hr => (seq_eval (fun a => evC a f) (leafF f) (lvD f) rho H (ext r)
      (cons_of_ext (ext r) rho r hr (cons_ext_self r))).symm)

end Found.Pnp506

#print axioms Found.Pnp506.vars_of_pathV
#print axioms Found.Pnp506.vars_seq
#print axioms Found.Pnp506.detL_mem
#print axioms Found.Pnp506.cons_ext_self
#print axioms Found.Pnp506.resp_evC
#print axioms Found.Pnp506.base_count
