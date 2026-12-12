/-
  T330 piece 559. found/Pnp559 -- the counting algorithm on adaptive trees, all levels (route W,
  algorithmic side: #SAT for layered circuits of constant depth by the depth reduction of
  Impagliazzo, Matthews and Paturi on partial cubes, with no side constraints).

  The path terms of a tree on the variables below n use only those variables (paths_inS), so do
  the leaves swT T (swT_allT) and the step circuit of Pnp558 (stepL_allT). The completion count
  depends only on the values on the consistent completions (cmp_on). cntK n k t b f rho counts a
  layered circuit of depth t: at depth 0 by the sequence tree of Pnp506, at depth t + 1 by the sum
  over the leaves of the adaptive tree of the leaf DNFs (Pnp557.sumKT) of the count of the step
  circuit at depth t. It is exact (cntK_count):
      cntK n k t b f rho = cmp (evC . f) n rho.
    * cntK;
    * paths_inS, swT_allT, stepL_allT, cmp_on, cntK_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp558
import found.Pnp465

namespace Found.Pnp559

open Found.Pnp327 (upd)
open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext Resp cmp ext_of_upd cmp_some cmp_none)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT leafD_nil col_allT)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp422 (VarsDT dtCnt)
open Found.Pnp426 (seqT cons_of_ext)
open Found.Pnp460 (negC)
open Found.Pnp461 (kd pre alld_pre)
open Found.Pnp465 (allT_subL allT_neg)
open Found.Pnp506 (leafF base_count resp_evC cons_ext_self)
open Found.Pnp555 (Fit)
open Found.Pnp556 (swT fit_shape)
open Found.Pnp557 (TV tv_mem sumKT sumKT_count)
open Found.Pnp558 (stepL stepL_any)

theorem paths_inS (n : Nat) : forall (c : Bool) (T : DT) (t : Term), VarsDT n T -> t ∈ pathsT c T ->
    InS (fun x => x < n) t
  | c, .leaf b, t, _, h => by
    rw [leafD_nil b c t h]
    intro u hu
    exact nomatch hu
  | c, .node v l r, t, hv, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h1
      rw [e]
      intro u hu
      have hu' : u ∈ v :: vs t' := hu
      cases hu' with
      | head => exact hv.1
      | tail _ h' => exact paths_inS n c l t' hv.2.1 ht' u h'
    | inr h2 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h2
      rw [e]
      intro u hu
      have hu' : u ∈ v :: vs t' := hu
      cases hu' with
      | head => exact hv.1
      | tail _ h' => exact paths_inS n c r t' hv.2.2 ht' u h'

theorem swT_allT (n : Nat) (T : DT) (hT : VarsDT n T) : AllT (InS (fun x => x < n)) (swT T) :=
  fun D' hD' t ht => by
    cases hD' with
    | tail _ h2 => cases h2
    | head =>
      obtain ⟨c, cm, tc⟩ := mem_map_inv negT (negD (pathsT false T)) t ht
      obtain ⟨t0, m0, c0⟩ := mem_map_inv negT _ c cm
      rw [tc, c0]
      exact inS_negT _ _ (inS_negT _ _ (paths_inS n false T t0 hT m0))

theorem sw_all (n : Nat) (Ts : List DT) (hT : TV n Ts) :
    forall o, o ∈ Ts.map swT -> AllT (InS (fun x => x < n)) o := by
  intro o ho
  obtain ⟨T, hm, e⟩ := mem_map_inv swT Ts o ho
  rw [e]
  exact swT_allT n T (tv_mem n Ts T hT hm)

/-- The step circuit uses only variables below n. -/
theorem stepL_allT (n k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (_hs : AllT (InS (fun x => x < n)) f)
    (Ts : List DT) (hT : TV n Ts) (sigma : Nat -> Option Bool) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    AllT (InS (fun x => x < n)) (stepL t b f Ts) := by
  have hd := alld_pre (t + 1) b f hl
  unfold pre at hd hf
  unfold stepL
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hd hf
    exact col_allT _ _ (allT_subL _ f (Ts.map swT) [] hd (fit_shape k sigma (lvD f) Ts hf) (sw_all n Ts hT)).1
  | false =>
    rw [e] at hd hf
    exact allT_neg _ (fun t h => inS_negT _ t h) _
      (col_allT _ _ (allT_subL _ (negC f) (Ts.map swT) [] hd (fit_shape k sigma (lvD (negC f)) Ts hf)
        (sw_all n Ts hT)).1)

/-- The completion count depends only on the consistent completions. -/
theorem cmp_on (P Q : (Nat -> Bool) -> Bool) : forall (n : Nat) (rho : Nat -> Option Bool),
    (forall r, Ext rho r -> P (ext r) = Q (ext r)) -> cmp P n rho = cmp Q n rho
  | 0, rho, H => congrArg Found.Pnp335.b2n (H rho (fun _ _ x => x))
  | n + 1, rho, H => by
    cases e : rho n with
    | some b =>
      rw [cmp_some P n rho b e, cmp_some Q n rho b e]
      exact cmp_on P Q n rho H
    | none =>
      rw [cmp_none P n rho e, cmp_none Q n rho e,
        cmp_on P Q n (upd rho n true) (fun r hr => H r (ext_of_upd rho r n true e hr)),
        cmp_on P Q n (upd rho n false) (fun r hr => H r (ext_of_upd rho r n false e hr))]

/-- The counting algorithm on adaptive trees. -/
def cntK (n k : Nat) : Nat -> Bool -> LC -> (Nat -> Option Bool) -> Nat
  | 0, _, f, rho => dtCnt n (seqT (leafF f) (lvD f) rho) rho
  | t + 1, b, f, rho => sumKT (fun Ts s => cntK n k t b (stepL t b f Ts) s) k (lvD (pre (t + 1) b f)) [] rho

/-- The counting algorithm on adaptive trees is exact. -/
theorem cntK_count (n k : Nat) : forall (t : Nat) (b : Bool) (f : LC) (rho : Nat -> Option Bool),
    Lay t b f -> AllT (InS (fun x => x < n)) f -> cntK n k t b f rho = cmp (fun a => evC a f) n rho
  | 0, _, f, rho, _, hs => base_count n f hs rho
  | t + 1, b, f, rho, hl, hs => by
    have hp : AllT (InS (fun x => x < n)) (pre (t + 1) b f) := by
      unfold pre
      cases kd (t + 1) b with
      | true => exact hs
      | false => exact allT_neg _ (fun t h => inS_negT _ t h) f hs
    refine sumKT_count (fun a => evC a f) (resp_evC f) n _ k (lvD (pre (t + 1) b f)) [] [] rho hp True.intro True.intro ?_
    intro sigma Ts _ hF hT
    have hst := stepL_any k t b f hl Ts sigma hF
    show cntK n k t b (stepL t b f Ts) sigma = _
    rw [cntK_count n k t b (stepL t b f Ts) sigma hst.1 (stepL_allT n k t b f hl hs Ts hT sigma hF)]
    exact cmp_on _ _ n sigma (fun r hr => hst.2 (ext r) (cons_of_ext (ext r) sigma r hr (cons_ext_self r)))

end Found.Pnp559

#print axioms Found.Pnp559.paths_inS
#print axioms Found.Pnp559.swT_allT
#print axioms Found.Pnp559.sw_all
#print axioms Found.Pnp559.stepL_allT
#print axioms Found.Pnp559.cmp_on
#print axioms Found.Pnp559.cntK_count
