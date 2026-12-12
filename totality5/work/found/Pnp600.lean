/-
  T330 piece 600. found/Pnp600 -- #SAT for layered circuits of constant depth on the IMP-style
  trees of a chosen star set, with the next level renamed to the free variables of each leaf
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3, the counting
  algorithm in the form whose work is bounded by Pnp596.star_leaves).

  cntQS counts a layered circuit of depth t on n variables: at depth 0 (one bottom formula) by the
  branching search of Pnp522.cntN (base_cnt); at depth t + 1 it takes the star set u = selQ of Pnp596 with L n stars and D n fixed
  places, and adds over the 2^(D n) bit lists bs the sum over the leaves sigma of the IMP-style tree
  at fill u bs (Pnp591.sumQT) of the count of the renamed next-level circuit nxQ (Pnp598) on the
  stars of the leaf. If L n + D n = n for all n and the fuel is at least the number of variables,
      cntQS ... t b f n = cmp (evC . f) n (fun _ => none)                    (cntQS_count),
  by Pnp599.split_fill, Pnp591.sumQT_count, Pnp598.layerQ and Pnp599.leaf_bridge.
    * cntQS;
    * stars_le, pre_inS, base_cnt, cntQS_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp599
import found.Pnp592
import found.Pnp526

namespace Found.Pnp600

open Found.Pnp335 (cmp)
open Found.Pnp339 (DT)
open Found.Pnp365 (get vecFrom len_vec)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS inS_negT)
open Found.Pnp439 (BL)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_neg)
open Found.Pnp471 (fill)
open Found.Pnp478 (sumL)
open Found.Pnp506 (resp_evC)
open Found.Pnp337 (negT negD)
open Found.Pnp520 (cmp_ext)
open Found.Pnp522 (cntN cntN_cnf cntN_dnf vb_of_inS vb_of_neg)
open Found.Pnp591 (sumQT sumQT_count)
open Found.Pnp596 (selQ selQ_mem)
open Found.Pnp598 (nxQ layerQ)
open Found.Pnp599 (leaf_bridge split_fill)

/-- #SAT on the IMP-style trees of the chosen star set, the next level renamed on each leaf. -/
def cntQS (k fuel : Nat) (L D : Nat -> Nat) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, f, n => cntN n [] f
  | t + 1, b, f, n => sumL (fun bs => sumQT (fun Ts s => cntQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n))

theorem stars_le : forall v : List (Option Bool), stars v <= v.length
  | [] => Nat.le_refl 0
  | none :: v => Nat.succ_le_succ (stars_le v)
  | some _ :: v => Nat.le_trans (stars_le v) (Nat.le_succ _)

theorem pre_inS (n t : Nat) (b : Bool) (f : LC) (hs : AllT (InS (fun x => x < n)) f) :
    AllT (InS (fun x => x < n)) (pre t b f) := by
  unfold pre
  cases kd t b with
  | true => exact hs
  | false => exact allT_neg _ (fun t h => inS_negT _ t h) f hs

/-- The base: one bottom formula counted by the branching search. -/
theorem base_cnt (m : Nat) : forall (b : Bool) (f : LC), Lay 0 b f -> AllT (InS (fun x => x < m)) f ->
    cntN m [] f = cmp (fun a => evC a f) m (fun _ => none)
  | true, f, h, hs => by
    obtain ⟨D, e⟩ := h
    subst e
    rw [cntN_dnf m [] D (fun c hc => nomatch hc) (fun t ht => vb_of_inS m t (hs D (List.Mem.head _) t ht))]
    exact cmp_ext _ _ (fun a => rfl) m _
  | false, f, h, hs => by
    obtain ⟨C, e⟩ := h
    subst e
    rw [cntN_cnf m [] C (fun c hc => nomatch hc)
      (fun c hc => vb_of_neg m c (hs (negD C) (List.Mem.head _) (negT c) (Found.Pnp368.mem_map' negT C c hc)))]
    exact cmp_ext _ _ (fun a => rfl) m _

/-- The counting algorithm on the chosen star sets is exact. -/
theorem cntQS_count (k fuel N : Nat) (L D : Nat -> Nat) (hLD : forall n, L n + D n = n) (hfu : N <= fuel) :
    forall (t : Nat) (b : Bool) (f : LC) (n : Nat), n <= N -> Lay t b f -> AllT (InS (fun x => x < n)) f ->
      cntQS k fuel L D t b f n = cmp (fun a => evC a f) n (fun _ => none)
  | 0, b, f, n, _, hl, hs => base_cnt n b f hl hs
  | t + 1, b, f, n, hn, hl, hs => by
    have hu := selQ_mem (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)
    have e := split_fill (fun a => evC a f) (resp_evC f) (L n) (D n) _ hu
    rw [hLD n] at e
    show sumL (fun bs => sumQT (fun Ts s => cntQS k fuel L D t b (nxQ t b f n Ts s) (stars (vecFrom s 0 n)))
      k fuel (lvD (pre (t + 1) b f)) []
      (get (fill (selQ (fun _ => DT.leaf false) k fuel (lvD (pre (t + 1) b f)) (L n) (D n)) bs))) (BL (D n)) = _
    rw [← e]
    refine Found.Pnp485.sum_congr _ _ (BL (D n)) (fun bs _ => ?_)
    refine sumQT_count (fun a => evC a f) (resp_evC f) n _ k fuel (Nat.le_trans hn hfu) (lvD (pre (t + 1) b f)) [] []
      _ (pre_inS n (t + 1) b f hs) True.intro True.intro ?_
    intro sigma Ts _ hF hT
    have hq := layerQ k t n b f hl Ts hT hs sigma hF (fun _ => false)
    have hsn : stars (vecFrom sigma 0 n) <= N := by
      have h1 := stars_le (vecFrom sigma 0 n)
      rw [len_vec] at h1
      exact Nat.le_trans h1 hn
    show cntQS k fuel L D t b (nxQ t b f n Ts sigma) (stars (vecFrom sigma 0 n)) = _
    rw [cntQS_count k fuel N L D hLD hfu t b (nxQ t b f n Ts sigma) (stars (vecFrom sigma 0 n)) hsn hq.1
      (fun D' hD' u hu x hx => (hq.2.1 D' hD' u hu).2.1 x hx)]
    exact leaf_bridge f (nxQ t b f n Ts sigma) n hs sigma (fun c => (layerQ k t n b f hl Ts hT hs sigma hF c).2.2.2)

end Found.Pnp600

#print axioms Found.Pnp600.stars_le
#print axioms Found.Pnp600.pre_inS
#print axioms Found.Pnp600.base_cnt
#print axioms Found.Pnp600.cntQS_count
