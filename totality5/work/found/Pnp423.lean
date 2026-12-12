/-
  T330 piece 423. found/Pnp423 -- restriction trees with decision trees at the leaves
  (route W, algorithmic side: the subcube partition of satisfiability for bounded-depth circuits).

  A restriction tree T splits the cube by querying variables; at each leaf, reached with the path
  restriction sigma, a decision tree f sigma takes over (graft). A query of a variable already
  fixed by the restriction follows the fixed branch. If every f sigma computes P on the total
  assignments consistent with sigma, the grafted tree computes P below the root restriction
  (graft_eval), and Pnp422.dt_count counts the satisfying completions on it (graft_count).
    * graft;
    * ext_trans, ext_upd, cons_ext, graft_eval, vars_graft, graft_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp422

namespace Found.Pnp423

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (ext Cons cons_upd beq_eq)
open Found.Pnp335 (cmp Resp Ext ext_some)
open Found.Pnp339 (DT evalDT)
open Found.Pnp422 (VarsDT dtCnt dt_count eval_t eval_f)

/-- Graft the decision tree f sigma at each leaf of T, sigma the path restriction. -/
def graft (f : (Nat -> Option Bool) -> DT) : DT -> (Nat -> Option Bool) -> DT
  | .leaf _, rho => f rho
  | .node v l t, rho => match rho v with
    | some true => graft f t rho
    | some false => graft f l rho
    | none => .node v (graft f l (upd rho v false)) (graft f t (upd rho v true))

theorem ext_trans (r s u : Nat -> Option Bool) (h1 : Ext r s) (h2 : Ext s u) : Ext r u :=
  fun w b h => h2 w b (h1 w b h)

theorem ext_upd (rho : Nat -> Option Bool) (v : Nat) (b : Bool) (hv : rho v = none) : Ext rho (upd rho v b) :=
  fun w c h => by
    cases e : Nat.beq w v with
    | true =>
      rw [beq_eq w v e, hv] at h
      nomatch h
    | false =>
      rw [upd_other rho v w b e]
      exact h

theorem cons_ext (rho r : Nat -> Option Bool) (h : Ext rho r) : Cons (ext r) rho :=
  fun w b hw => ext_some r w b (h w b hw)

theorem graft_eval (f : (Nat -> Option Bool) -> DT) (a : Nat -> Bool) (c : Bool) :
    forall (T : DT) (rho : Nat -> Option Bool), Cons a rho ->
      (forall sigma, Ext rho sigma -> Cons a sigma -> evalDT a (f sigma) = c) ->
      evalDT a (graft f T rho) = c
  | .leaf _, rho, hc, H => H rho (fun _ _ h => h) hc
  | .node v l t, rho, hc, H => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g : graft f (.node v l t) rho = graft f t rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact graft_eval f a c t rho hc H
      | false =>
        have g : graft f (.node v l t) rho = graft f l rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact graft_eval f a c l rho hc H
    | none =>
      have g : graft f (.node v l t) rho = .node v (graft f l (upd rho v false)) (graft f t (upd rho v true)) := by
        show (match rho v with
          | some true => graft f t rho
          | some false => graft f l rho
          | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
        rw [e]
      rw [g]
      cases ha : a v with
      | true =>
        rw [eval_t a v _ _ ha]
        exact graft_eval f a c t (upd rho v true) (cons_upd a rho v true hc ha)
          (fun s hs hcs => H s (ext_trans _ _ _ (ext_upd rho v true e) hs) hcs)
      | false =>
        rw [eval_f a v _ _ ha]
        exact graft_eval f a c l (upd rho v false) (cons_upd a rho v false hc ha)
          (fun s hs hcs => H s (ext_trans _ _ _ (ext_upd rho v false e) hs) hcs)

theorem vars_graft (f : (Nat -> Option Bool) -> DT) (n : Nat) :
    forall (T : DT) (rho : Nat -> Option Bool), VarsDT n T ->
      (forall sigma, Ext rho sigma -> VarsDT n (f sigma)) -> VarsDT n (graft f T rho)
  | .leaf _, rho, _, H => H rho (fun _ _ h => h)
  | .node v l t, rho, hv, H => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g : graft f (.node v l t) rho = graft f t rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact vars_graft f n t rho hv.2.2 H
      | false =>
        have g : graft f (.node v l t) rho = graft f l rho := by
          show (match rho v with
            | some true => graft f t rho
            | some false => graft f l rho
            | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
          rw [e]
        rw [g]
        exact vars_graft f n l rho hv.2.1 H
    | none =>
      have g : graft f (.node v l t) rho = .node v (graft f l (upd rho v false)) (graft f t (upd rho v true)) := by
        show (match rho v with
          | some true => graft f t rho
          | some false => graft f l rho
          | none => DT.node v (graft f l (upd rho v false)) (graft f t (upd rho v true))) = _
        rw [e]
      rw [g]
      exact ⟨hv.1,
        vars_graft f n l (upd rho v false) hv.2.1 (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v false e) hs)),
        vars_graft f n t (upd rho v true) hv.2.2 (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v true e) hs))⟩

/-- Counting the satisfying completions of rho on the grafted tree. -/
theorem graft_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (f : (Nat -> Option Bool) -> DT)
    (T : DT) (rho : Nat -> Option Bool) (hT : VarsDT n T)
    (hfv : forall sigma, Ext rho sigma -> VarsDT n (f sigma))
    (hf : forall sigma a, Ext rho sigma -> Cons a sigma -> P a = evalDT a (f sigma)) :
    dtCnt n (graft f T rho) rho = cmp P n rho :=
  dt_count P hP n (graft f T rho) rho (vars_graft f n T rho hT hfv)
    (fun r hr => (graft_eval f (ext r) (P (ext r)) T rho (cons_ext rho r hr)
      (fun s hs hcs => (hf s (ext r) hs hcs).symm)).symm)

end Found.Pnp423

#print axioms Found.Pnp423.ext_trans
#print axioms Found.Pnp423.ext_upd
#print axioms Found.Pnp423.cons_ext
#print axioms Found.Pnp423.graft_eval
#print axioms Found.Pnp423.vars_graft
#print axioms Found.Pnp423.graft_count
