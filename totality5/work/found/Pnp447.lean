/-
  T330 piece 447. found/Pnp447 -- the block chains of a region (route W, algorithmic side: the
  regions of the switching algorithm of Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  For a region (p, mask) of Pnp446.regs, the targeted DNFs D_{i_1}, D_{i_2}, ... were followed along
  full paths q_1, q_2, ... of their canonical trees, each longer than k, with p = q_1 ++ q_2 ++ ...
  Each q_j gives a covering block chain (Pnp430.chain_of_blkC, Pnp429.ct_blocksC) with answers q_j,
  so the region has block chains over the targeted subsequence with answers p, the side conditions
  of the counting (sizes, PB shape, block variables = path variables, each a variable of a term),
  and every block list with more than k answers (WideS (k+1); reg_chain). This is the input of the
  pair count Pnp445.pair_count with c = k + 1.
    * reg_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp446

namespace Found.Pnp447

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (ct vs)
open Found.Pnp343 (ct_good)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp362 (mem_app_inv Blocks pis allB)
open Found.Pnp364 (fsts app_nil')
open Found.Pnp366 (fsts_app)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp429 (ct_blocksC)
open Found.Pnp430 (chain_of_blkC)
open Found.Pnp431 (chain_L)
open Found.Pnp435 (PBS)
open Found.Pnp436 (SzS szS_nil)
open Found.Pnp439 (nz sel)
open Found.Pnp443 (WideS)
open Found.Pnp438 (NeS)
open Found.Pnp446 (regs mem_bindL mem_longF)

/-- The block chains of a region. -/
theorem reg_chain (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool),
    pm ∈ regs k Ds rho -> (forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t) ->
    Exists fun bss : List Blocks => ChainS (sel Ds pm.2) rho bss /\ pisS bss = pm.1 /\ PBS bss /\
      SzS (sel Ds pm.2) bss /\ allBS bss = fsts pm.1 /\
      (forall u, u ∈ allBS bss -> Exists fun D => D ∈ Ds /\ Exists fun t : Term => t ∈ D /\ u ∈ vs t) /\
      WideS (k + 1) bss /\ NeS bss
  | [], rho, pm, hm, _ => by
    cases Found.Pnp115.mem_cons_cases hm with
    | inl e =>
      rw [e]
      exact ⟨[], True.intro, rfl, True.intro, True.intro, rfl, (fun u hu => nomatch hu), True.intro, True.intro⟩
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, hm, hcs => by
    have hcD : forall t, t ∈ D -> Cst t := hcs D (List.Mem.head Ds)
    have hcs' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> Cst t := fun D' hD => hcs D' (List.Mem.tail D hD)
    cases mem_app_inv _ _ hm with
    | inl h1 =>
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]
      obtain ⟨bss, hc, hp, hpb, hsz, ha, hv, hw, hne⟩ := reg_chain k Ds rho pm' hpm' hcs'
      refine ⟨bss, hc, hp, hpb, hsz, ha, fun u hu => ?_, hw, hne⟩
      obtain ⟨D', hD', t, ht, hut⟩ := hv u hu
      exact ⟨D', List.Mem.tail D hD', t, ht, hut⟩
    | inr h2 =>
      obtain ⟨q, hq, hpm⟩ := mem_bindL _ pm _ h2
      obtain ⟨pm', hpm', e⟩ := mem_map_inv _ _ pm hpm
      rw [e]
      obtain ⟨⟨c, hfc⟩, hlen⟩ := mem_longF k (ct D rho) q hq
      obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ :=
        chain_of_blkC D rho q hcD (ct_blocksC c D rho q hfc) (ct_good D rho q (.leaf c) hfc)
      obtain ⟨bss, hcs2, hp2, hpb2, hsz2, ha2, hv2, hw2, hne2⟩ := reg_chain k Ds (updL rho q) pm' hpm' hcs'
      have hnb : 1 <= bs.length := by
        cases bs with
        | nil =>
          have e0 : q = [] := hp.symm
          rw [e0] at hlen
          exact absurd hlen (Nat.not_succ_le_zero k)
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hwb : nz bs = true -> k + 1 <= (pis bs).length := fun _ => by rw [hp]; exact hlen
      have hvb : forall u, u ∈ allB bs -> Exists fun D' => D' ∈ D :: Ds /\ Exists fun t : Term => t ∈ D' /\ u ∈ vs t :=
        fun u hu => by
          obtain ⟨t, ht, hut⟩ := hv u hu
          exact ⟨D, List.Mem.head Ds, t, ht, hut⟩
      have hvs : forall u, u ∈ allBS bss -> Exists fun D' => D' ∈ D :: Ds /\ Exists fun t : Term => t ∈ D' /\ u ∈ vs t :=
        fun u hu => by
          obtain ⟨D', hD', t, ht, hut⟩ := hv2 u hu
          exact ⟨D', List.Mem.tail D hD', t, ht, hut⟩
      cases bss with
      | nil =>
        have hp2' : pm'.1 = [] := hp2.symm
        refine ⟨[bs], chain_L bs D rho hc, ?_, ⟨hpb, True.intro⟩, ⟨hs, szS_nil _⟩, ?_, fun u hu => ?_,
          ⟨hwb, True.intro⟩, ⟨hnb, True.intro⟩⟩
        · show pis bs ++ [] = q ++ pm'.1
          rw [app_nil', hp, hp2', app_nil']
        · show allB bs ++ [] = fsts (q ++ pm'.1)
          rw [app_nil', ha, hp2', app_nil']
        · have hu' : u ∈ allB bs ++ [] := hu
          cases mem_app_inv (allB bs) [] hu' with
          | inl h4 => exact hvb u h4
          | inr h4 => exact nomatch h4
      | cons b2 bss' =>
        refine ⟨bs :: b2 :: bss', ⟨hc, ?_⟩, ?_, ⟨hpb, hpb2⟩, ⟨hs, hsz2⟩, ?_, fun u hu => ?_, ⟨hwb, hw2⟩, ⟨hnb, hne2⟩⟩
        · rw [hp]; exact hcs2
        · show pis bs ++ pisS (b2 :: bss') = q ++ pm'.1
          rw [hp, hp2]
        · show allB bs ++ allBS (b2 :: bss') = fsts (q ++ pm'.1)
          rw [ha, ha2, fsts_app]
        · cases mem_app_inv (allB bs) (allBS (b2 :: bss')) hu with
          | inl h4 => exact hvb u h4
          | inr h4 => exact hvs u h4

end Found.Pnp447

#print axioms Found.Pnp447.reg_chain
