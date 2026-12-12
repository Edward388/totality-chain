/-
  T330 piece 449. found/Pnp449 -- counting the regions of the switching algorithm with paths of a
  given length (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  A region (p, mask) of Pnp446.regs has one mask entry per DNF (reg_len) and at most |p| / (k+1)
  entries true, since every targeted DNF was followed along a path longer than k (reg_trues). Its
  path is a path of the canonical tree of the targeted subsequence (Pnp446.reg_follows), so it queries
  only free variables (Pnp437.seqT_good) and its variables are distinct (Pnp367.nf_dist); with the
  chains of Pnp447.reg_chain the (mask, side information, code) of a triple (restriction, path,
  mask) is in BLc m t x prodL (VK n k) (QL w s) (Pnp438.code_mem) and determines the triple
  (Pnp445.relP_inj). So, for s < (k+1)(t+1),
      #{(rho, region of rho with a path of length s) : rho with k0 + s stars} <=
        cnt m t * (cR n k0 * (8 w)^s)                                              (region_count).
    * reg_len, reg_trues, eqTR, region_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp448

namespace Found.Pnp449

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get)
open Found.Pnp367 (nf_dist)
open Found.Pnp368 (NodupB eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL len_prodL mem_prodL len_app)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_sound mem_map_inv)
open Found.Pnp373 (rel_le eqBB eqBB_eq eqBB_refl)
open Found.Pnp426 (seqT)
open Found.Pnp434 (QL len_ql)
open Found.Pnp437 (seqT_good)
open Found.Pnp438 (code_mem eqQ eqQ_eq eqQ_refl)
open Found.Pnp439 (sel sel_mem eqBL)
open Found.Pnp442 (trues BLc cnt len_blc_cnt mem_blc)
open Found.Pnp443 (le_of_mul_lt)
open Found.Pnp445 (RelP relP_inj)
open Found.Pnp446 (regs mem_bindL mem_longF reg_follows)
open Found.Pnp447 (reg_chain)

theorem reg_len (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool),
    pm ∈ regs k Ds rho -> pm.2.length = Ds.length
  | [], _, pm, hm => by
    cases Found.Pnp115.mem_cons_cases hm with
    | inl e => rw [e]; rfl
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, hm => by
    cases mem_app_inv _ _ hm with
    | inl h1 =>
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]; exact congrArg Nat.succ (reg_len k Ds rho pm' hpm')
    | inr h2 =>
      obtain ⟨q, _, hpm⟩ := mem_bindL _ pm _ h2
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm hpm
      rw [e]; exact congrArg Nat.succ (reg_len k Ds (updL rho q) pm' hpm')

theorem reg_trues (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool),
    pm ∈ regs k Ds rho -> (k + 1) * trues pm.2 <= pm.1.length
  | [], _, pm, hm => by
    cases Found.Pnp115.mem_cons_cases hm with
    | inl e => rw [e]; exact Nat.le_refl 0
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, hm => by
    cases mem_app_inv _ _ hm with
    | inl h1 =>
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]; exact reg_trues k Ds rho pm' hpm'
    | inr h2 =>
      obtain ⟨q, hq, hpm⟩ := mem_bindL _ pm _ h2
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm hpm
      rw [e]
      have ih := reg_trues k Ds (updL rho q) pm' hpm'
      have hl := (mem_longF k (ct D rho) q hq).2
      show (k + 1) * (trues pm'.2 + 1) <= (q ++ pm'.1).length
      rw [len_app]
      show (k + 1) * trues pm'.2 + (k + 1) <= q.length + pm'.1.length
      rw [Nat.add_comm q.length]
      exact Nat.add_le_add ih hl

/-- Equality test on triples (restriction, path, mask). -/
def eqTR : (List (Option Bool) × List (Nat × Bool)) × List Bool -> (List (Option Bool) × List (Nat × Bool)) × List Bool -> Bool :=
  eqP (eqP (eqL eqOB) (eqL (eqP (fun a b => Nat.beq a b) eqBB))) (eqL eqBB)

/-- The regions with paths of length s, over all restrictions with k0 + s stars. -/
theorem region_count (Ds : List DNF) (n k0 s w k t : Nat)
    (hst : s < (k + 1) * (t + 1)) (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < n)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hL : NodupB eqTR L)
    (hb : forall x, x ∈ L -> x.1.1 ∈ VK n (k0 + s) /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) /\ x.1.2.length = s) :
    L.length <= cnt Ds.length t * (cR n k0 * (w * 4 * 2) ^ s) := by
  rw [← len_blc_cnt Ds.length t, ← len_vk n k0, ← len_ql w s, Nat.mul_comm (VK n k0).length,
    ← len_prodL (VK n k0) (QL w s), ← len_prodL (prodL (VK n k0) (QL w s)) (BLc Ds.length t)]
  refine rel_le eqTR (eqP eqBL (eqP (eqL eqQ) (eqL eqOB)))
    (eqP_refl _ _ (eqP_refl _ _ (eqL_refl eqOB eqOB_refl)
      (eqL_refl _ (eqP_refl _ _ (fun a => Found.Pnp115.beq_self a) eqBB_refl))) (eqL_refl eqBB eqBB_refl))
    (eqP_eq eqBL _ (eqL_eq eqBB eqBB_eq) (eqP_eq (eqL eqQ) (eqL eqOB) (eqL_eq eqQ eqQ_eq) (eqL_eq eqOB eqOB_eq)))
    (eqP_refl eqBL _ (eqL_refl eqBB eqBB_refl)
      (eqP_refl (eqL eqQ) (eqL eqOB) (eqL_refl eqQ eqQ_refl) (eqL_refl eqOB eqOB_refl)))
    (fun x mm => mm.1 = x.2 /\ RelP (sel Ds x.2) n x.1 mm.2) L _ hL (fun x hx => ?_) ?_
  · obtain ⟨hv, hr, hl⟩ := hb x hx
    obtain ⟨bss, hc, hp, hpb, hsz, ha, hvars, hwd, hne⟩ := reg_chain k Ds (get x.1.1) (x.1.2, x.2) hr hcs
    have hf := reg_follows (fun _ => DT.leaf false) k Ds (get x.1.1) (x.1.2, x.2) hr
    have hnf := seqT_good (fun _ => DT.leaf false) (fun _ => ⟨false, rfl⟩) (sel Ds x.2) (get x.1.1) x.1.2 _ hf
    have ht : trues x.2 <= t := le_of_mul_lt (k + 1) _ t s (by rw [← hl]; exact reg_trues k Ds _ _ hr) hst
    have hmask := mem_blc x.2 t ht
    rw [reg_len k Ds _ _ hr] at hmask
    have hd : Found.Pnp366.DistV (Found.Pnp428.allBS bss) := by rw [ha]; exact nf_dist x.1.2 _ hnf
    have hlen : (Found.Pnp428.pisS bss).length = s := by rw [hp]; exact hl
    have ha' : Found.Pnp428.allBS bss = fsts (Found.Pnp428.pisS bss) := by rw [hp]; exact ha
    have hlt : forall u, u ∈ Found.Pnp428.allBS bss -> u < n := fun u hu => by
      obtain ⟨D, hD, tm, htm, hut⟩ := hvars u hu
      exact hn D hD tm htm u hut
    have cm := code_mem (sel Ds x.2) n k0 s w (fun D hD => hw D (sel_mem D Ds x.2 hD)) x.1.1 hv bss hc hpb hsz
      hne hd hlen ha' hlt
    exact ⟨(x.2, _), mem_prodL _ _ cm.1 (BLc Ds.length t) x.2 hmask, rfl, bss, hc, hpb, hlt, cm.2, hd, ha', hp, rfl⟩
  · intro x y mm hx hy hRx hRy
    have e1 : x.2 = y.2 := hRx.1.symm.trans hRy.1
    have hRy2 : RelP (sel Ds x.2) n y.1 mm.2 := by rw [e1]; exact hRy.2
    have e2 : x.1 = y.1 := relP_inj (sel Ds x.2) n x.1 y.1 mm.2 (vk_sound n (k0 + s) x.1.1 (hb x hx).1).1
      (vk_sound n (k0 + s) y.1.1 (hb y hy).1).1 hRx.2 hRy2
    have e3 : x = (x.1, x.2) := rfl
    have e4 : y = (y.1, y.2) := rfl
    rw [e3, e4, e1, e2]

end Found.Pnp449

#print axioms Found.Pnp449.reg_len
#print axioms Found.Pnp449.reg_trues
#print axioms Found.Pnp449.region_count
