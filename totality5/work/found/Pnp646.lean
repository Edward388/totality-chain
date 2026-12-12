/-
  T330 piece 646. found/Pnp646 -- the depth of the computation tree from the layer invariant
  (route W, algorithmic side: Pnp645.Bnd2 discharged by Pnp598.layerQ).

  A tree whose paths query free variables below n (Good and VarsDT) has height at most the number
  of free variables below n (ht_nfree); so every canonical tree ct E rho of a DNF with variables
  below n has height at most n (ht_ct_le). The level predicate OKL M N (Lay, variables below n,
  at most M DNFs, n <= N) satisfies Bnd2 M N N (bnd_layer): the DNF count and the variables pass
  to pre (Pnp469.lv_pre, Pnp485.pre_inS), canonical trees of the level have height at most N, and
  after a fitting list of canonical trees layerQ gives the next level with at most as many DNFs and
  variables below stars (vecFrom rho 0 n) <= n. Hence from an OKL level call the stack loop with
  fuel t Q + 1 (Q = M P + 2, P = fuel (N + 2) + 2) returns cntQG after at most (t Q + 2) times the
  base calls steps (loop_layer).
    * OKL;
    * mx_le', mx_succ, ht_nfree, ht_ct_le, tv_ctl, bnd_layer, loop_layer.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp645
import found.Pnp644
import found.Pnp643
import found.Pnp600
import found.Pnp591

namespace Found.Pnp646

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp343 (Good ct_good)
open Found.Pnp365 (vecFrom len_vec)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT good_node)
open Found.Pnp391 (InS ct_in)
open Found.Pnp422 (VarsDT ht mx)
open Found.Pnp423 (ext_upd)
open Found.Pnp461 (pre)
open Found.Pnp506 (vars_of_pathV)
open Found.Pnp522 (cntN)
open Found.Pnp555 (Fit)
open Found.Pnp557 (TV)
open Found.Pnp573 (upd_self)
open Found.Pnp574 (nfree nfree_lt)
open Found.Pnp576 (nfree_le)
open Found.Pnp598 (nxQ layerQ)
open Found.Pnp634 (cntQG)
open Found.Pnp635 (nd iterG run_tree)
open Found.Pnp637 (ON lfO vO kidsO kids_ne)
open Found.Pnp638 (cntQB cntQB_cnt)
open Found.Pnp642 (HOk QQ)
open Found.Pnp643 (tv_cntQB lv_cntQB)
open Found.Pnp644 (ht_full len_fsts)
open Found.Pnp645 (CtOk CtL Bnd2 fin_cnt2)

theorem mx_le' : forall a b c : Nat, a <= c -> b <= c -> mx a b <= c
  | 0, _, _, _, hb => hb
  | _ + 1, 0, _, ha, _ => ha
  | _ + 1, _ + 1, 0, ha, _ => absurd ha (Nat.not_succ_le_zero _)
  | a + 1, b + 1, c + 1, ha, hb =>
    Nat.succ_le_succ (mx_le' a b c (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem mx_succ (x y z : Nat) (hx : x + 1 <= z) (hy : y + 1 <= z) : mx x y + 1 <= z := by
  cases z with
  | zero => exact absurd hx (Nat.not_succ_le_zero _)
  | succ z' => exact Nat.succ_le_succ (mx_le' x y z' (Nat.le_of_succ_le_succ hx) (Nat.le_of_succ_le_succ hy))

/-- A tree querying free variables below n has height at most the free variables below n. -/
theorem ht_nfree (n : Nat) : forall (T : DT) (rho : Nat -> Option Bool), Good rho T -> VarsDT n T -> ht T <= nfree rho n
  | .leaf _, _, _, _ => Nat.zero_le _
  | .node v l r, rho, hg, hv => by
    have ⟨h0, hl, hr⟩ := good_node rho v l r hg
    have a := ht_nfree n l (upd rho v false) hl hv.2.1
    have b := ht_nfree n r (upd rho v true) hr hv.2.2
    have la := nfree_lt rho (upd rho v false) (ext_upd rho v false h0) v false h0 (upd_self rho v false) n hv.1
    have lb := nfree_lt rho (upd rho v true) (ext_upd rho v true h0) v true h0 (upd_self rho v true) n hv.1
    show mx (ht l) (ht r) + 1 <= nfree rho n
    exact mx_succ _ _ _ (Nat.le_trans (Nat.succ_le_succ a) la) (Nat.le_trans (Nat.succ_le_succ b) lb)

/-- Canonical trees of a DNF with variables below n have height at most n. -/
theorem ht_ct_le (n : Nat) (E : DNF) (hE : forall t, t ∈ E -> forall u, u ∈ vs t -> u < n)
    (rho : Nat -> Option Bool) : ht (ct E rho) <= n :=
  Nat.le_trans (ht_nfree n (ct E rho) rho (ct_good E rho) (vars_of_pathV n _ (ct_in (fun u => u < n) E hE rho)))
    (nfree_le rho n)

/-- Canonical trees of DNFs with variables below n have variables below n. -/
theorem tv_ctl (n : Nat) : forall (Ds : List DNF) (Ts : List DT),
    (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) -> CtL Ds Ts -> TV n Ts
  | [], [], _, _ => True.intro
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h
  | E :: Ds, T :: Ts, hD, h => by
    have ⟨⟨r, e⟩, h2⟩ := h
    refine ⟨?_, tv_ctl n Ds Ts (fun D hm => hD D (List.Mem.tail E hm)) h2⟩
    rw [e]
    exact vars_of_pathV n _ (ct_in (fun u => u < n) E (hD E (List.Mem.head Ds)) r)

/-- The level predicate. -/
def OKL (M N : Nat) (t : Nat) (b : Bool) (f : LC) (n : Nat) : Prop :=
  Lay t b f /\ AllT (InS (fun x => x < n)) f /\ (lvD f).length <= M /\ n <= N

/-- The level predicate gives the bounds of Pnp645. -/
theorem bnd_layer (M N : Nat) : Bnd2 M N N (OKL M N) := by
  intro t b f n h
  have ⟨hl, hs, hm, hn⟩ := h
  have hsp : AllT (InS (fun x => x < n)) (pre (t + 1) b f) := Found.Pnp485.pre_inS _ (t + 1) b f hs
  refine ⟨?_, fun E hE => ⟨?_, ?_⟩, fun acc rho hf hc => ?_⟩
  · rw [Found.Pnp469.lv_pre]
    exact hm
  · intro rho
    rw [ht_full, len_fsts, Found.Pnp571.lpath_len]
    exact Nat.le_trans (ht_ct_le n E (hsp E hE) rho) hn
  · intro rho
    exact Nat.le_trans (ht_ct_le n E (hsp E hE) rho) hn
  · have hT : TV n acc := tv_ctl n _ acc hsp hc
    have ⟨r1, r2, r3, _⟩ := layerQ N t n b f hl acc hT hs rho hf (fun _ => false)
    refine ⟨r1, fun D hD u hu => (r2 D hD u hu).2.1, Nat.le_trans r3 hm, ?_⟩
    exact Nat.le_trans (Found.Pnp600.stars_le _) (Nat.le_trans (Nat.le_of_eq (len_vec rho n 0)) hn)

/-- From a level call with the level predicate, the stack loop with fuel t Q + 1 returns the count after at
  most (t Q + 2) times the base calls steps. -/
theorem loop_layer (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (hok : OKL M N t b f n) :
    iterG lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch)
        (nd lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n)) (0, [(t * QQ M fuel N + 1, .lvl t b f n)]) =
      (cntQG k fuel L D ch t b f n, []) /\
    nd lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n) <=
      (t * QQ M fuel N + 1 + 1) * cntQB k fuel L D ch (fun _ _ => 1) t b f n := by
  have hF := fin_cnt2 k fuel D ch M N N (OKL M N) (bnd_layer M N) t b f n hok
  have ⟨r1, r2⟩ := run_tree lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch) (kids_ne k fuel D ch)
    (t * QQ M fuel N + 1) (.lvl t b f n)
  rw [tv_cntQB k fuel L D ch _ t b f n _ hF, cntQB_cnt] at r1
  rw [lv_cntQB k fuel L D ch t b f n _ hF] at r2
  exact ⟨r1, r2⟩

end Found.Pnp646

#print axioms Found.Pnp646.mx_le'
#print axioms Found.Pnp646.mx_succ
#print axioms Found.Pnp646.ht_nfree
#print axioms Found.Pnp646.ht_ct_le
#print axioms Found.Pnp646.tv_ctl
#print axioms Found.Pnp646.bnd_layer
#print axioms Found.Pnp646.loop_layer
