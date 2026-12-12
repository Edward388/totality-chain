/-
  T330 piece 561. found/Pnp561 -- a path of the adaptive partial tree gives block chains
  (route W, algorithmic side: the switching count of Pnp438--Pnp441 applies to the adaptive tree).

  The same as Pnp436.seq_chain2 for Pnp551.seqK: a skipped DNF contributes the empty block list
  (Chain, PB and Sz hold for it trivially, and it changes neither the restriction nor the answers),
  a grafted one the blocks of its canonical tree. So a path of length s of the adaptive tree gives
  chains with s answers over the whole sequence, and the counts of bad restrictions (Pnp439,
  Pnp440) bound how often the adaptive tree has height at least s.
    * seqK_chain2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp560

namespace Found.Pnp561

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp341 (Follows)
open Found.Pnp343 (ct_good)
open Found.Pnp344 (updL)
open Found.Pnp345 (follows_leaf)
open Found.Pnp350 (Cst)
open Found.Pnp356 (ct_blocksF)
open Found.Pnp362 (mem_app_inv Blocks pis allB)
open Found.Pnp364 (fsts app_nil' Sz)
open Found.Pnp366 (fsts_app)
open Found.Pnp370 (chain_of_blk3)
open Found.Pnp426 (seqT)
open Found.Pnp428 (ChainS pisS allBS)
open Found.Pnp429 (ct_blocksC)
open Found.Pnp430 (chain_of_blkC)
open Found.Pnp431 (chain_L graft_split)
open Found.Pnp435 (PBS)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft)
open Found.Pnp551 (stepK seqK)
open Found.Pnp436 (SzS szS_nil)

theorem seqK_chain2 (h : (Nat -> Option Bool) -> DT) (hh : forall sigma, Exists fun c => h sigma = .leaf c) (k : Nat) :
    forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (T' : DT),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t) -> Follows p (seqK h k Ds rho) T' ->
      Exists fun bss : List Blocks => ChainS Ds rho bss /\ pisS bss = p /\ PBS bss /\ SzS Ds bss /\
        allBS bss = fsts p /\
        (forall u, u ∈ allBS bss -> Exists fun D => D ∈ Ds /\ Exists fun t : Term => t ∈ D /\ u ∈ vs t)
  | [], rho, p, T', _, hf => by
    obtain ⟨c, hc⟩ := hh rho
    have hf' : Follows p (.leaf c) T' := by rw [<- hc]; exact hf
    have hp : p = [] := follows_leaf c p T' hf'
    exact ⟨[], True.intro, hp.symm, True.intro, True.intro, by rw [hp]; rfl, fun u hu => nomatch hu⟩
  | D :: Ds, rho, p, T', hcs, hf => by
    have hcD : forall t, t ∈ D -> Cst t := hcs D (List.Mem.head Ds)
    have hcs' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> Cst t := fun D' hD => hcs D' (List.Mem.tail D hD)
    have hf0 : Follows p (stepK (Nat.ble (ht (ct D rho)) k) (seqK h k Ds rho)
        (graft (seqK h k Ds) (ct D rho) rho)) T' := hf
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      rw [hb] at hf0
      obtain ⟨bss, hcs2, hp2, hpb2, hsz2, ha2, hv2⟩ := seqK_chain2 h hh k Ds rho p T' hcs' hf0
      have hv' : forall u, u ∈ allBS bss -> Exists fun D' => D' ∈ D :: Ds /\ Exists fun t : Term => t ∈ D' /\ u ∈ vs t :=
        fun u hu => match hv2 u hu with
          | ⟨D', hD', t, ht', hut⟩ => ⟨D', List.Mem.tail D hD', t, ht', hut⟩
      cases bss with
      | nil => exact ⟨[[]], True.intro, hp2, ⟨True.intro, True.intro⟩, ⟨True.intro, szS_nil Ds⟩, ha2, hv'⟩
      | cons b2 bss' =>
        exact ⟨[] :: b2 :: bss', ⟨True.intro, hcs2⟩, hp2, ⟨True.intro, hpb2⟩, ⟨True.intro, hsz2⟩, ha2, hv'⟩
    | false =>
      rw [hb] at hf0
      have hf : Follows p (graft (seqK h k Ds) (ct D rho) rho) T' := hf0
      cases graft_split (seqK h k Ds) (ct D rho) rho p T' (ct_good D rho) hf with
      | inl h1 =>
        obtain ⟨T'', hT⟩ := h1
        obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ :=
          chain_of_blk3 D rho p hcD (ct_blocksF D rho p T'' hT) (ct_good D rho p T'' hT)
        refine ⟨[bs], hc, ?_, ⟨hpb, True.intro⟩, ⟨hs, szS_nil Ds⟩, ?_, fun u hu => ?_⟩
        · show pis bs ++ [] = p
          rw [app_nil', hp]
        · show allB bs ++ [] = fsts p
          rw [app_nil', ha]
        · have hu' : u ∈ allB bs ++ [] := hu
          cases mem_app_inv (allB bs) [] hu' with
          | inl h3 =>
            obtain ⟨t, ht, hut⟩ := hv u h3
            exact ⟨D, List.Mem.head Ds, t, ht, hut⟩
          | inr h3 => exact nomatch h3
      | inr h2 =>
        obtain ⟨p1, p2, c, ep, h1, h3⟩ := h2
        obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ :=
          chain_of_blkC D rho p1 hcD (ct_blocksC c D rho p1 h1) (ct_good D rho p1 (.leaf c) h1)
        obtain ⟨bss, hcs2, hp2, hpb2, hsz2, ha2, hv2⟩ := seqK_chain2 h hh k Ds (updL rho p1) p2 T' hcs' h3
        cases bss with
        | nil =>
          have hp2' : p2 = [] := hp2.symm
          refine ⟨[bs], chain_L bs D rho hc, ?_, ⟨hpb, True.intro⟩, ⟨hs, szS_nil Ds⟩, ?_, fun u hu => ?_⟩
          · show pis bs ++ [] = p
            rw [app_nil', hp, ep, hp2', app_nil']
          · show allB bs ++ [] = fsts p
            rw [app_nil', ha, ep, hp2', app_nil']
          · have hu' : u ∈ allB bs ++ [] := hu
            cases mem_app_inv (allB bs) [] hu' with
            | inl h4 =>
              obtain ⟨t, ht, hut⟩ := hv u h4
              exact ⟨D, List.Mem.head Ds, t, ht, hut⟩
            | inr h4 => exact nomatch h4
        | cons b2 bss' =>
          refine ⟨bs :: b2 :: bss', ⟨hc, ?_⟩, ?_, ⟨hpb, hpb2⟩, ⟨hs, hsz2⟩, ?_, fun u hu => ?_⟩
          · rw [hp]; exact hcs2
          · show pis bs ++ pisS (b2 :: bss') = p
            rw [hp, hp2, ep]
          · show allB bs ++ allBS (b2 :: bss') = fsts p
            rw [ha, ha2, ep, fsts_app]
          · cases mem_app_inv (allB bs) (allBS (b2 :: bss')) hu with
            | inl h4 =>
              obtain ⟨t, ht, hut⟩ := hv u h4
              exact ⟨D, List.Mem.head Ds, t, ht, hut⟩
            | inr h4 =>
              obtain ⟨D', hD', t, ht, hut⟩ := hv2 u h4
              exact ⟨D', List.Mem.tail D hD', t, ht, hut⟩

end Found.Pnp561

#print axioms Found.Pnp561.seqK_chain2
