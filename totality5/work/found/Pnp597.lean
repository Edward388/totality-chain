/-
  T330 piece 597. found/Pnp597 -- witness trees restricted to a leaf, and the step circuit on the
  free variables of the leaf (route W, algorithmic side: the depth reduction of Impagliazzo,
  Matthews and Paturi on partial cubes; the next level must be a circuit on the free variables of
  the leaf, so that it can be renamed to 0, 1, ... and counted again).

  rT T rho follows rho at the fixed variables of T and keeps the free ones, updating rho below a
  kept query. On assignments consistent with rho it has the value of T (rT_ev), it is no higher
  (rT_ht), it queries only variables free in rho, below n when T does (rT_vars), and every path is
  NF for rho (rT_good, Pnp343.Good). So a witness list that fits the DNFs on the region of a leaf
  sigma still fits after restriction (fit_rT). For any property P of terms kept by negation, the
  step circuit of Pnp558 built from trees whose CNFs swT have all terms in P has all leaf terms in P
  (stepL_allP); this gives variables in any set S (stepL_allS) and, for trees good for sigma, free
  distinct variables (stepL_free). It has at most as many leaf DNFs as f (lv_stepL, as Pnp468.lv_GR).
    * rT, VarsS, TVS, TGood;
    * mx_le, mx_mono, good_nodeI, rT_st, rT_sf, rT_nn, rT_ev, rT_ht, vars_mono, rT_vars, rT_good, fit_rT,
      tvs_rT, tg_rT, tvs_mem, tg_mem, paths_inSS, swT_terms, swT_allS, free_negT, swT_free, stepL_allP, stepL_allS, stepL_free, lv_nxK, lv_stepL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp559
import found.Pnp468

namespace Found.Pnp597

open Found.Pnp327 (upd)
open Found.Pnp329 (Cons cons_upd)
open Found.Pnp337 (Term DNF negT negD)
open Found.Pnp339 (DT vs evalDT)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp375 (pathsT)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp342 (sub_upd)
open Found.Pnp343 (Good NF good_leaf)
open Found.Pnp387 (AllT FreeD leafD_nil col_allT good_node paths_ok vs_negT)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp422 (VarsDT ht mx eval_t eval_f le_mx_l le_mx_r)
open Found.Pnp460 (negC)
open Found.Pnp461 (kd pre alld_pre)
open Found.Pnp465 (allT_subL allT_neg)
open Found.Pnp555 (Fit)
open Found.Pnp556 (swT fit_shape)
open Found.Pnp558 (stepL)
open Found.Pnp383 (col)
open Found.Pnp395 (NE lay_ne lv_col)
open Found.Pnp458 (rep_subL)
open Found.Pnp468 (rep_lv lv_neg ne_neg)
open Found.Pnp460 (alld_neg)
open Found.Pnp461 (lay_alld lay_allc)
open Found.Pnp456 (AllD)
open Found.Pnp556 (nxK)

/-- The tree restricted to rho: fixed queries are followed, free ones kept with rho updated. -/
def rT : DT -> (Nat -> Option Bool) -> DT
  | .leaf b, _ => .leaf b
  | .node v l t, rho => match rho v with
    | some true => rT t rho
    | some false => rT l rho
    | none => .node v (rT l (upd rho v false)) (rT t (upd rho v true))

/-- Every query satisfies S. -/
def VarsS (S : Nat -> Prop) : DT -> Prop
  | .leaf _ => True
  | .node v l t => S v /\ VarsS S l /\ VarsS S t

def TVS (S : Nat -> Prop) : List DT -> Prop
  | [] => True
  | T :: Ts => VarsS S T /\ TVS S Ts

def TGood (rho : Nat -> Option Bool) : List DT -> Prop
  | [] => True
  | T :: Ts => Good rho T /\ TGood rho Ts

theorem mx_le : forall a b c : Nat, a <= c -> b <= c -> mx a b <= c
  | 0, _, _, _, h => h
  | _ + 1, 0, _, h, _ => h
  | a + 1, _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, c + 1, h1, h2 =>
    Nat.succ_le_succ (mx_le a b c (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem mx_mono (a b c d : Nat) (h1 : a <= c) (h2 : b <= d) : mx a b <= mx c d :=
  mx_le a b (mx c d) (Nat.le_trans h1 (le_mx_l c d)) (Nat.le_trans h2 (le_mx_r c d))

theorem good_nodeI (rho : Nat -> Option Bool) (v : Nat) (l r : DT) (hv : rho v = none)
    (hl : Good (upd rho v false) l) (hr : Good (upd rho v true) r) : Good rho (.node v l r) :=
  fun p T' hf => by
    cases p with
    | nil => exact True.intro
    | cons y p' =>
      obtain ⟨w, b⟩ := y
      obtain ⟨ew, hf'⟩ := hf
      have hp : NF (upd rho v b) p' := by
        cases b with
        | true => exact hr p' T' hf'
        | false => exact hl p' T' hf'
      rw [ew]
      exact ⟨hv, hp⟩

theorem rT_st (rho : Nat -> Option Bool) (v : Nat) (l t : DT) (h : rho v = some true) :
    rT (.node v l t) rho = rT t rho := by
  show (match rho v with
    | some true => rT t rho
    | some false => rT l rho
    | none => DT.node v (rT l (upd rho v false)) (rT t (upd rho v true))) = rT t rho
  rw [h]

theorem rT_sf (rho : Nat -> Option Bool) (v : Nat) (l t : DT) (h : rho v = some false) :
    rT (.node v l t) rho = rT l rho := by
  show (match rho v with
    | some true => rT t rho
    | some false => rT l rho
    | none => DT.node v (rT l (upd rho v false)) (rT t (upd rho v true))) = rT l rho
  rw [h]

theorem rT_nn (rho : Nat -> Option Bool) (v : Nat) (l t : DT) (h : rho v = none) :
    rT (.node v l t) rho = DT.node v (rT l (upd rho v false)) (rT t (upd rho v true)) := by
  show (match rho v with
    | some true => rT t rho
    | some false => rT l rho
    | none => DT.node v (rT l (upd rho v false)) (rT t (upd rho v true))) =
      DT.node v (rT l (upd rho v false)) (rT t (upd rho v true))
  rw [h]

theorem rT_ev (a : Nat -> Bool) : forall (T : DT) (rho : Nat -> Option Bool), Cons a rho ->
    evalDT a (rT T rho) = evalDT a T
  | .leaf _, _, _ => rfl
  | .node v l t, rho, hc => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [rT_st rho v l t e, rT_ev a t rho hc, eval_t a v l t (hc v true e)]
      | false => rw [rT_sf rho v l t e, rT_ev a l rho hc, eval_f a v l t (hc v false e)]
    | none =>
      rw [rT_nn rho v l t e]
      cases ea : a v with
      | true => rw [eval_t a v _ _ ea, eval_t a v l t ea, rT_ev a t (upd rho v true) (cons_upd a rho v true hc ea)]
      | false => rw [eval_f a v _ _ ea, eval_f a v l t ea, rT_ev a l (upd rho v false) (cons_upd a rho v false hc ea)]

theorem rT_ht : forall (T : DT) (rho : Nat -> Option Bool), ht (rT T rho) <= ht T
  | .leaf _, _ => Nat.le_refl 0
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        rw [rT_st rho v l t e]
        exact Nat.le_trans (rT_ht t rho) (Nat.le_trans (le_mx_r (ht l) (ht t)) (Nat.le_succ _))
      | false =>
        rw [rT_sf rho v l t e]
        exact Nat.le_trans (rT_ht l rho) (Nat.le_trans (le_mx_l (ht l) (ht t)) (Nat.le_succ _))
    | none =>
      rw [rT_nn rho v l t e]
      exact Nat.succ_le_succ (mx_mono _ _ _ _ (rT_ht l _) (rT_ht t _))

theorem vars_mono (S S' : Nat -> Prop) (h : forall x, S x -> S' x) : forall T : DT, VarsS S T -> VarsS S' T
  | .leaf _, _ => True.intro
  | .node _ l t, hv => ⟨h _ hv.1, vars_mono S S' h l hv.2.1, vars_mono S S' h t hv.2.2⟩

/-- The restricted tree queries free variables below n. -/
theorem rT_vars (n : Nat) : forall (T : DT) (rho : Nat -> Option Bool), VarsDT n T ->
    VarsS (fun x => x < n /\ rho x = none) (rT T rho)
  | .leaf _, _, _ => True.intro
  | .node v l t, rho, h => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [rT_st rho v l t e]; exact rT_vars n t rho h.2.2
      | false => rw [rT_sf rho v l t e]; exact rT_vars n l rho h.2.1
    | none =>
      rw [rT_nn rho v l t e]
      refine ⟨⟨h.1, e⟩, ?_, ?_⟩
      · exact vars_mono _ _ (fun x hx => ⟨hx.1, sub_upd rho v false x hx.2⟩) _ (rT_vars n l _ h.2.1)
      · exact vars_mono _ _ (fun x hx => ⟨hx.1, sub_upd rho v true x hx.2⟩) _ (rT_vars n t _ h.2.2)

/-- Every path of the restricted tree is NF for rho. -/
theorem rT_good : forall (T : DT) (rho : Nat -> Option Bool), Good rho (rT T rho)
  | .leaf c, rho => good_leaf rho c
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [rT_st rho v l t e]; exact rT_good t rho
      | false => rw [rT_sf rho v l t e]; exact rT_good l rho
    | none =>
      rw [rT_nn rho v l t e]
      exact good_nodeI rho v _ _ e (rT_good l _) (rT_good t _)

/-- A fitting witness list still fits after restriction to the leaf. -/
theorem fit_rT (k : Nat) (sigma : Nat -> Option Bool) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts sigma -> Fit k Ds (Ts.map (fun T => rT T sigma)) sigma
  | [], [], _ => True.intro
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: Ds, T :: Ts, h =>
    ⟨Nat.le_trans (rT_ht T sigma) h.1, fun a hc => (h.2.1 a hc).trans (rT_ev a T sigma hc).symm,
      fit_rT k sigma Ds Ts h.2.2⟩

theorem tvs_rT (n : Nat) (sigma : Nat -> Option Bool) : forall Ts : List DT, Found.Pnp557.TV n Ts ->
    TVS (fun x => x < n /\ sigma x = none) (Ts.map (fun T => rT T sigma))
  | [], _ => True.intro
  | T :: Ts, h => ⟨rT_vars n T sigma h.1, tvs_rT n sigma Ts h.2⟩

theorem tg_rT (sigma : Nat -> Option Bool) : forall Ts : List DT, TGood sigma (Ts.map (fun T => rT T sigma))
  | [] => True.intro
  | T :: Ts => ⟨rT_good T sigma, tg_rT sigma Ts⟩

theorem tvs_mem (S : Nat -> Prop) : forall (Ts : List DT) (T : DT), TVS S Ts -> T ∈ Ts -> VarsS S T
  | [], _, _, hm => nomatch hm
  | _ :: Ts, T, h, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact tvs_mem S Ts T h.2 h'

theorem tg_mem (rho : Nat -> Option Bool) : forall (Ts : List DT) (T : DT), TGood rho Ts -> T ∈ Ts -> Good rho T
  | [], _, _, hm => nomatch hm
  | _ :: Ts, T, h, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact tg_mem rho Ts T h.2 h'

theorem paths_inSS (S : Nat -> Prop) : forall (c : Bool) (T : DT) (t : Term), VarsS S T -> t ∈ pathsT c T ->
    InS S t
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
      | tail _ h' => exact paths_inSS S c l t' hv.2.1 ht' u h'
    | inr h2 =>
      obtain ⟨t', ht', e⟩ := mem_map_inv _ _ t h2
      rw [e]
      intro u hu
      have hu' : u ∈ v :: vs t' := hu
      cases hu' with
      | head => exact hv.1
      | tail _ h' => exact paths_inSS S c r t' hv.2.2 ht' u h'

/-- Terms of swT T: the paths negated twice. -/
theorem swT_terms (P : Term -> Prop) (hP : forall t, P t -> P (negT t)) (T : DT)
    (hT : forall t, t ∈ pathsT false T -> P t) : AllT P (swT T) :=
  fun D' hD' t ht => by
    cases hD' with
    | tail _ h2 => cases h2
    | head =>
      obtain ⟨c, cm, tc⟩ := mem_map_inv negT (negD (pathsT false T)) t ht
      obtain ⟨t0, m0, c0⟩ := mem_map_inv negT _ c cm
      rw [tc, c0]
      exact hP _ (hP _ (hT t0 m0))

theorem swT_allS (S : Nat -> Prop) (T : DT) (hT : VarsS S T) : AllT (InS S) (swT T) :=
  swT_terms (InS S) (fun t h => inS_negT S t h) T (fun t ht => paths_inSS S false T t hT ht)

theorem free_negT (rho : Nat -> Option Bool) (t : Term) (h : FreeD rho t) : FreeD rho (negT t) := by
  unfold FreeD
  rw [vs_negT]
  exact h

theorem swT_free (rho : Nat -> Option Bool) (T : DT) (hT : Good rho T) : AllT (FreeD rho) (swT T) :=
  swT_terms (FreeD rho) (free_negT rho) T (fun t ht => paths_ok false T rho hT t ht)

/-- The step circuit has all leaf terms in P when the CNFs of the witnesses do. -/
theorem stepL_allP (P : Term -> Prop) (hP : forall t, P t -> P (negT t)) (k t : Nat) (b : Bool) (f : LC)
    (hl : Lay (t + 1) b f) (Ts : List DT) (hT : forall T, T ∈ Ts -> AllT P (swT T))
    (sigma : Nat -> Option Bool) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    AllT P (stepL t b f Ts) := by
  have hd := alld_pre (t + 1) b f hl
  have hos : forall o, o ∈ Ts.map swT -> AllT P o := by
    intro o ho
    obtain ⟨T, hm, e⟩ := mem_map_inv swT Ts o ho
    rw [e]
    exact hT T hm
  unfold pre at hd hf
  unfold stepL
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hd hf
    exact col_allT _ _ (allT_subL _ f (Ts.map swT) [] hd (fit_shape k sigma (lvD f) Ts hf) hos).1
  | false =>
    rw [e] at hd hf
    exact allT_neg _ hP _
      (col_allT _ _ (allT_subL _ (negC f) (Ts.map swT) [] hd (fit_shape k sigma (lvD (negC f)) Ts hf) hos).1)

theorem stepL_allS (S : Nat -> Prop) (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f)
    (Ts : List DT) (hT : TVS S Ts) (sigma : Nat -> Option Bool) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    AllT (InS S) (stepL t b f Ts) :=
  stepL_allP (InS S) (fun t h => inS_negT S t h) k t b f hl Ts
    (fun T hm => swT_allS S T (tvs_mem S Ts T hT hm)) sigma hf

theorem stepL_free (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f)
    (Ts : List DT) (sigma : Nat -> Option Bool) (hT : TGood sigma Ts) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    AllT (FreeD sigma) (stepL t b f Ts) :=
  stepL_allP (FreeD sigma) (free_negT sigma) k t b f hl Ts
    (fun T hm => swT_free sigma T (tg_mem sigma Ts T hT hm)) sigma hf

/-- Replacing the DNF leaves by the CNFs of the witnesses does not add leaves. -/
theorem lv_nxK (f : LC) (hn : NE f) (hf : AllD f) (Ts : List DT)
    (hs : (Ts.map swT).map (fun _ => ()) = (lvD f).map (fun _ => ())) :
    (lvD (col (nxK f Ts))).length <= (lvD f).length := by
  have hrep := rep_subL f (Ts.map swT) [] hf hs (fun o ho => by
    obtain ⟨T, _, e⟩ := mem_map_inv swT Ts o ho
    exact ⟨negD (pathsT false T), e⟩)
  have r := rep_lv f _ hrep.1 hn
  exact Nat.le_trans (lv_col _ r.1) (Nat.le_of_eq r.2)

/-- The step circuit has at most as many leaf DNFs as the circuit. -/
theorem lv_stepL (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (Ts : List DT)
    (sigma : Nat -> Option Bool) (hf : Fit k (lvD (pre (t + 1) b f)) Ts sigma) :
    (lvD (stepL t b f Ts)).length <= (lvD f).length := by
  have hn := lay_ne (t + 1) b f hl
  unfold pre at hf
  unfold stepL
  cases e : kd (t + 1) b with
  | true =>
    rw [e] at hf
    exact lv_nxK f hn (lay_alld (t + 1) b f hl e) Ts (fit_shape k sigma (lvD f) Ts hf)
  | false =>
    rw [e] at hf
    rw [lv_neg]
    have h1 := lv_nxK (negC f) (ne_neg f hn) (alld_neg f (lay_allc (t + 1) b f hl e)) Ts
      (fit_shape k sigma (lvD (negC f)) Ts hf)
    rw [lv_neg] at h1
    exact h1

end Found.Pnp597

#print axioms Found.Pnp597.mx_le
#print axioms Found.Pnp597.mx_mono
#print axioms Found.Pnp597.good_nodeI
#print axioms Found.Pnp597.rT_st
#print axioms Found.Pnp597.rT_sf
#print axioms Found.Pnp597.rT_nn
#print axioms Found.Pnp597.rT_ev
#print axioms Found.Pnp597.rT_ht
#print axioms Found.Pnp597.vars_mono
#print axioms Found.Pnp597.rT_vars
#print axioms Found.Pnp597.rT_good
#print axioms Found.Pnp597.fit_rT
#print axioms Found.Pnp597.tvs_rT
#print axioms Found.Pnp597.tg_rT
#print axioms Found.Pnp597.tvs_mem
#print axioms Found.Pnp597.tg_mem
#print axioms Found.Pnp597.paths_inSS
#print axioms Found.Pnp597.swT_terms
#print axioms Found.Pnp597.swT_allS
#print axioms Found.Pnp597.free_negT
#print axioms Found.Pnp597.swT_free
#print axioms Found.Pnp597.stepL_allP
#print axioms Found.Pnp597.stepL_allS
#print axioms Found.Pnp597.stepL_free
#print axioms Found.Pnp597.lv_nxK
#print axioms Found.Pnp597.lv_stepL
