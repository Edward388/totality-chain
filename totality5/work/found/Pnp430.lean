/-
  T330 piece 430. found/Pnp430 -- a path that ends at a leaf gives a covering block chain
  (route W, algorithmic side: fourth counting piece of the extended switching lemma).

  Pnp370.chain_of_blk3 for paths with the block structure BlkC of Pnp429 (every queried term is
  queried to the end): the chain it gives is a covering chain (Pnp362.Chain), as Pnp427.dec_okQ
  needs for every DNF of a sequence but the last (chain_of_blkC). chain_skip and chain_head are
  Pnp364.chainL_skip and chainL_head for Chain.
    * chain_skip, chain_head, chain_of_blkC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp429

namespace Found.Pnp430

open Found.Pnp329 (ext)
open Found.Pnp337 (Term DNF evalTerm)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp353 (pick)
open Found.Pnp359 (onL)
open Found.Pnp362 (Blocks Chain pis allB mem_app_inv)
open Found.Pnp364 (fsts asg_updL nf_app app_nil' Sz sz_mono one_block)
open Found.Pnp366 (fsts_app)
open Found.Pnp367 (mem_vs_D)
open Found.Pnp370 (sat_of_asg PB)
open Found.Pnp429 (BlkC)
open Found.Pnp115 (mem_cons_cases)

/-- A skipped term (falsified by rho) joins the prefix of the first block. -/
theorem chain_skip (t : Term) (D : DNF) (rho : Nat -> Option Bool) (hft : falsT rho t = true) :
    forall bs : Blocks, Chain D rho bs -> Chain (t :: D) rho bs
  | [], _ => True.intro
  | (t', S, pi) :: bs, hc => by
    obtain ⟨D1, D2, hD, hD1, rest⟩ := hc
    refine ⟨t :: D1, D2, ?_, ?_, rest⟩
    · rw [hD]; rfl
    · intro u hu
      cases mem_cons_cases hu with
      | inl e => rw [e]; exact hft
      | inr hu' => exact hD1 u hu'

/-- The first block of a covering chain whose term is the head of the DNF. -/
theorem chain_head (t : Term) (S : List Nat) (pi : List (Nat × Bool)) (bs : Blocks) (D : DNF)
    (rho : Nat -> Option Bool) (hct : Cst t) (hf : falsT rho t = false)
    (hB : forall v, v ∈ pick t S -> rho v = none) (hpiB : forall x, x ∈ pi -> x.1 ∈ pick t S)
    (hBpi : forall v, v ∈ pick t S -> onL v pi = true)
    (hcov : forall w, w ∈ vs t -> w ∈ pick t S \/ Asg rho w)
    (hrest : Chain D (updL rho pi) bs) : Chain (t :: D) rho ((t, S, pi) :: bs) :=
  Exists.intro [] (Exists.intro D (And.intro rfl (And.intro (fun _ hu => nomatch hu)
    (And.intro hct (And.intro hf (And.intro hB (And.intro hpiB (And.intro hBpi
      (And.intro hcov hrest)))))))))

/-- A path that ends at a leaf gives a covering chain. -/
theorem chain_of_blkC : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
    (forall t, t ∈ D -> Cst t) -> BlkC D rho p -> NF rho p ->
    Exists fun bs : Blocks => Chain D rho bs /\ pis bs = p /\ Sz D bs /\ allB bs = fsts p /\
      (forall u, u ∈ allB bs -> Exists fun t : Term => t ∈ D /\ u ∈ vs t) /\ PB bs
  | [], _, p, _, hb, _ => by
    have hp : p = [] := hb
    refine ⟨[], True.intro, hp.symm, True.intro, by rw [hp]; rfl, (fun u hu => nomatch hu), True.intro⟩
  | t :: D, rho, p, hcst, hb, hnf => by
    have hcst' : forall u, u ∈ D -> Cst u := fun u hu => hcst u (List.Mem.tail t hu)
    have hsub : forall u, u ∈ D -> u ∈ t :: D := fun u hu => List.Mem.tail t hu
    cases hb with
    | inl hskip =>
      obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ := chain_of_blkC D rho p hcst' hskip.2 hnf
      refine ⟨bs, chain_skip t D rho hskip.1 bs hc, hp, sz_mono D (t :: D) hsub bs hs, ha,
        fun u hu => ?_, hpb⟩
      obtain ⟨t', ht', hu'⟩ := hv u hu
      exact ⟨t', List.Mem.tail t ht', hu'⟩
    | inr hblk =>
      obtain ⟨hf, hsplit⟩ := hblk
      have hct : Cst t := hcst t (List.Mem.head D)
      obtain ⟨p1, p2, ep, hm, hasg, hrest⟩ := hsplit
      have hnf' : NF rho (p1 ++ p2) := by rw [← ep]; exact hnf
      have hn := nf_app p1 p2 rho hnf'
      cases p1 with
      | nil =>
        cases hrest with
        | inl hp2 =>
          have hp : p = [] := by rw [ep, hp2]; rfl
          exact ⟨[], True.intro, hp.symm, True.intro, by rw [hp]; rfl, (fun u hu => nomatch hu),
            True.intro⟩
        | inr hmore =>
          have hsat := sat_of_asg rho t hasg hf
          have hev : evalTerm (ext rho) t = false := hmore.1
          rw [hsat] at hev; cases hev
      | cons x q =>
        obtain ⟨S, hpk, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho (x :: q) hm hn.1
        have hcov : forall w, w ∈ vs t -> w ∈ pick t S \/ Asg rho w := fun w hw => by
          cases asg_updL rho (x :: q) w (hasg w hw) with
          | inl ho =>
            obtain ⟨y, hy, ey⟩ := Found.Pnp359.onL_true w (x :: q) ho
            rw [← ey]; exact Or.inl (hpiB y hy)
          | inr ha => exact Or.inr ha
        cases hrest with
        | inl hp2 =>
          refine ⟨[(t, S, x :: q)],
            chain_head t S (x :: q) [] D rho hct hf hB hpiB hBpi hcov True.intro,
            ?_, ⟨List.Mem.head D, hl, hi, True.intro⟩, ?_, ?_, ⟨hpk, (fun h => nomatch h), True.intro⟩⟩
          · rw [ep, hp2]; rfl
          · show pick t S ++ [] = fsts p
            rw [app_nil', hpk, ep, hp2, app_nil']
          · intro u hu
            have hu' : u ∈ pick t S ++ [] := hu
            rw [app_nil', hpk] at hu'
            exact mem_vs_D t (t :: D) (x :: q) hm (List.Mem.head D) u hu'
        | inr hmore =>
          obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ :=
            chain_of_blkC D (updL rho (x :: q)) p2 hcst' hmore.2 hn.2
          refine ⟨(t, S, x :: q) :: bs,
            chain_head t S (x :: q) bs D rho hct hf hB hpiB hBpi hcov hc, ?_,
            ⟨List.Mem.head D, hl, hi, sz_mono D (t :: D) hsub bs hs⟩, ?_, ?_,
            ⟨hpk, (fun h => nomatch h), hpb⟩⟩
          · show (x :: q) ++ pis bs = p
            rw [hp, ep]
          · show pick t S ++ allB bs = fsts p
            rw [hpk, ha, ep, fsts_app]
          · intro u hu
            cases mem_app_inv _ _ hu with
            | inl h1 =>
              rw [hpk] at h1
              exact mem_vs_D t (t :: D) (x :: q) hm (List.Mem.head D) u h1
            | inr h2 =>
              obtain ⟨t', ht', hu'⟩ := hv u h2
              exact ⟨t', List.Mem.tail t ht', hu'⟩

end Found.Pnp430

#print axioms Found.Pnp430.chain_skip
#print axioms Found.Pnp430.chain_head
#print axioms Found.Pnp430.chain_of_blkC
