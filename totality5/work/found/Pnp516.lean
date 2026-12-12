/-
  T330 piece 516. found/Pnp516 -- the base with one more restriction (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3: at the last level the fixed places of a star
  set are branched on, and on each restriction the circuit is counted on the common canonical tree
  of its leaf DNFs).

  fullT ps queries the variables ps one after another (a full tree), fixPos lists the fixed places
  (false marks) of a star set. For any tree T on the variables below n, the tree T with the
  sequence tree of the leaf DNFs grafted at every leaf (Pnp423.graft) computes f, so its count
  dtCnt is the number of satisfying assignments (baseR_count, by Pnp423.graft_count and
  Pnp507.cnt_cmp). With T = fullT (fixPos 0 u) the tree branches exactly on the fixed places of u.
    * fullT, fixPos, baseT, vars_fullT, baseR_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp515
import found.Pnp423

namespace Found.Pnp516

open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext)
open Found.Pnp339 (DT evalDT)
open Found.Pnp383 (LC evC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp422 (VarsDT dtCnt)
open Found.Pnp423 (graft graft_count)
open Found.Pnp426 (DetL seqT seq_eval)
open Found.Pnp439 (BL)
open Found.Pnp478 (cntB)
open Found.Pnp481 (toF)
open Found.Pnp505 (evC_det)
open Found.Pnp506 (leafF vars_seq detL_mem cons_ext_self resp_evC)
open Found.Pnp507 (cnt_cmp)
open Found.Pnp508 (none0)

/-- The full tree on the variables ps. -/
def fullT : List Nat -> DT
  | [] => .leaf false
  | v :: ps => .node v (fullT ps) (fullT ps)

/-- The fixed places (false marks) of a star set, from position i on. -/
def fixPos : Nat -> List Bool -> List Nat
  | _, [] => []
  | i, true :: u => fixPos (i + 1) u
  | i, false :: u => i :: fixPos (i + 1) u

/-- The base tree: T with the sequence tree of the leaf DNFs of f at every leaf. -/
def baseT (T : DT) (f : LC) : DT := graft (seqT (leafF f) (lvD f)) T none0

theorem vars_fullT (n : Nat) : forall ps : List Nat, (forall v, v ∈ ps -> v < n) -> VarsDT n (fullT ps)
  | [], _ => True.intro
  | v :: ps, h =>
    And.intro (h v (List.Mem.head ps))
      (And.intro (vars_fullT n ps (fun w hw => h w (List.Mem.tail v hw)))
        (vars_fullT n ps (fun w hw => h w (List.Mem.tail v hw))))

/-- The base with a first tree T counts the satisfying assignments. -/
theorem baseR_count (n : Nat) (f : LC) (hS : AllT (InS (fun x => x < n)) f) (T : DT) (hT : VarsDT n T) :
    dtCnt n (baseT T f) none0 = cntB (fun a => evC a f) ((BL n).map toF) := by
  have H : forall sigma, DetL (lvD f) sigma -> forall a, Cons a sigma ->
      evalDT a (leafF f sigma) = evC a f :=
    fun sigma hd a hc => evC_det (ext sigma) a f
      (fun D hD => detL_mem _ _ hd D hD (ext sigma) a (cons_ext_self sigma) hc)
  have hc := graft_count (fun a => evC a f) (resp_evC f) n (seqT (leafF f) (lvD f)) T none0 hT
    (fun sigma _ => vars_seq n (leafF f) (fun _ => True.intro) (lvD f) hS sigma)
    (fun sigma a _ hca => (seq_eval (fun a => evC a f) (leafF f) (lvD f) sigma
      (fun s' _ hd a' hc' => H s' hd a' hc') a hca).symm)
  show dtCnt n (graft (seqT (leafF f) (lvD f)) T none0) none0 = _
  rw [hc, Found.Pnp480.cnt_map]
  exact (cnt_cmp (fun a => evC a f) (resp_evC f) n).symm

end Found.Pnp516

#print axioms Found.Pnp516.vars_fullT
#print axioms Found.Pnp516.baseR_count
