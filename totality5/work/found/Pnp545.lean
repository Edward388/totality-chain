/-
  T330 piece 545. found/Pnp545 -- the region count with the masks in a given list (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3; first step to a region count
  in which the number of DNFs enters only through (1 + 4^-(k+1))^m).

  Pnp449.region_count counts the regions with paths of length s against all masks with at most t
  marked DNFs. Here the masks range over any list Mk containing them:
      #{regions with paths of length s, masks in Mk} <= |Mk| * cR n k0 * (8 w)^s   (region_countG),
  so the regions of one mask (Mk = [mk]) are counted without the subsequence factor.
    * region_countG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp544
import found.Pnp449

namespace Found.Pnp545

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
open Found.Pnp449 (eqTR reg_len reg_trues)

/-- The regions with paths of length s whose masks lie in a given list Mk. -/
theorem region_countG (Ds : List DNF) (n k0 s w k : Nat) (Mk : List (List Bool))
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < n)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hL : NodupB eqTR L)
    (hb : forall x, x ∈ L -> x.1.1 ∈ VK n (k0 + s) /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) /\ x.1.2.length = s)
    (hMk : forall x, x ∈ L -> x.2 ∈ Mk) :
    L.length <= Mk.length * (cR n k0 * (w * 4 * 2) ^ s) := by
  rw [← len_vk n k0, ← len_ql w s, Nat.mul_comm (VK n k0).length,
    ← len_prodL (VK n k0) (QL w s), ← len_prodL (prodL (VK n k0) (QL w s)) Mk]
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
    have hd : Found.Pnp366.DistV (Found.Pnp428.allBS bss) := by rw [ha]; exact nf_dist x.1.2 _ hnf
    have hlen : (Found.Pnp428.pisS bss).length = s := by rw [hp]; exact hl
    have ha' : Found.Pnp428.allBS bss = fsts (Found.Pnp428.pisS bss) := by rw [hp]; exact ha
    have hlt : forall u, u ∈ Found.Pnp428.allBS bss -> u < n := fun u hu => by
      obtain ⟨D, hD, tm, htm, hut⟩ := hvars u hu
      exact hn D hD tm htm u hut
    have cm := code_mem (sel Ds x.2) n k0 s w (fun D hD => hw D (sel_mem D Ds x.2 hD)) x.1.1 hv bss hc hpb hsz
      hne hd hlen ha' hlt
    exact ⟨(x.2, _), mem_prodL _ _ cm.1 Mk x.2 (hMk x hx), rfl, bss, hc, hpb, hlt, cm.2, hd, ha', hp, rfl⟩
  · intro x y mm hx hy hRx hRy
    have e1 : x.2 = y.2 := hRx.1.symm.trans hRy.1
    have hRy2 : RelP (sel Ds x.2) n y.1 mm.2 := by rw [e1]; exact hRy.2
    have e2 : x.1 = y.1 := relP_inj (sel Ds x.2) n x.1 y.1 mm.2 (vk_sound n (k0 + s) x.1.1 (hb x hx).1).1
      (vk_sound n (k0 + s) y.1.1 (hb y hy).1).1 hRx.2 hRy2
    have e3 : x = (x.1, x.2) := rfl
    have e4 : y = (y.1, y.2) := rfl
    rw [e3, e4, e1, e2]

end Found.Pnp545

#print axioms Found.Pnp545.region_countG
