/-
  T330 piece 370. found/Pnp370 -- the block chain of a long path, with nonempty blocks whose
  variables are listed in path order (route W, algorithmic side: thirty-third piece toward
  satisfiability of bounded-depth circuits).

  For counting, the side information should carry only the answer bits: the decoder can rebuild
  the answers from the block variables pick t S when they are listed in path order. chain_of_blk3
  is Pnp367.chain_of_blk2 with PB: every block has pick t S = fsts pi and a nonempty pi. A block can
  only be empty when its term has all variables assigned and is not falsified, so it is satisfied
  (sat_of_asg); such a block ends the path, and it is dropped.
    * sat_of_asg;
    * PB, chain_of_blk3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp369

namespace Found.Pnp370

open Found.Pnp329 (ext)
open Found.Pnp337 (Term DNF evalTerm)
open Found.Pnp339 (falsT litF vs Asg opp)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst lits_eval)
open Found.Pnp351 (notF_lits opp_false)
open Found.Pnp352 (vs_mem)
open Found.Pnp353 (pick)
open Found.Pnp356 (BlkF)
open Found.Pnp362 (Blocks pis allB mem_app_inv)
open Found.Pnp363 (ChainL)
open Found.Pnp364 (fsts asg_updL nf_app app_nil' Sz sz_mono one_block chainL_skip chainL_head)
open Found.Pnp366 (fsts_app)
open Found.Pnp367 (mem_vs_D)

/-- A term with all variables assigned and not falsified is satisfied. -/
theorem sat_of_asg (r : Nat -> Option Bool) (t : Term) (ha : forall w, w ∈ vs t -> Asg r w)
    (hf : falsT r t = false) : evalTerm (ext r) t = true := by
  refine lits_eval r t (fun l hl => ?_)
  obtain ⟨b, hb⟩ := ha l.2 (vs_mem t l hl)
  have hlf : litF r l = false := notF_lits r t hf l hl
  have hlf' : (match r l.2 with
    | none => false
    | some b => opp b l.1) = false := hlf
  rw [hb] at hlf'
  rw [hb, opp_false b l.1 hlf']

/-- Every block lists its variables in path order and is nonempty. -/
def PB : Blocks -> Prop
  | [] => True
  | (t, S, pi) :: bs => pick t S = fsts pi /\ (pi = [] -> False) /\ PB bs

theorem chain_of_blk3 : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
    (forall t, t ∈ D -> Cst t) -> BlkF D rho p -> NF rho p ->
    Exists fun bs : Blocks => ChainL D rho bs /\ pis bs = p /\ Sz D bs /\ allB bs = fsts p /\
      (forall u, u ∈ allB bs -> Exists fun t : Term => t ∈ D /\ u ∈ vs t) /\ PB bs
  | [], _, p, _, hb, _ => by
    have hp : p = [] := hb
    refine ⟨[], True.intro, hp.symm, True.intro, by rw [hp]; rfl, (fun u hu => nomatch hu), True.intro⟩
  | t :: D, rho, p, hcst, hb, hnf => by
    have hcst' : forall u, u ∈ D -> Cst u := fun u hu => hcst u (List.Mem.tail t hu)
    have hsub : forall u, u ∈ D -> u ∈ t :: D := fun u hu => List.Mem.tail t hu
    cases hb with
    | inl hskip =>
      obtain ⟨bs, hc, hp, hs, ha, hv, hpb⟩ := chain_of_blk3 D rho p hcst' hskip.2 hnf
      refine ⟨bs, chainL_skip t D rho hskip.1 bs hc, hp, sz_mono D (t :: D) hsub bs hs, ha,
        fun u hu => ?_, hpb⟩
      obtain ⟨t', ht', hu'⟩ := hv u hu
      exact ⟨t', List.Mem.tail t ht', hu'⟩
    | inr hblk =>
      obtain ⟨hf, hcase⟩ := hblk
      have hct : Cst t := hcst t (List.Mem.head D)
      cases hcase with
      | inl hall =>
        cases p with
        | nil => exact ⟨[], True.intro, rfl, True.intro, rfl, (fun u hu => nomatch hu), True.intro⟩
        | cons x q =>
          obtain ⟨S, hpk, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho (x :: q) hall hnf
          refine ⟨[(t, S, x :: q)],
            chainL_head t S (x :: q) [] D rho hct hf hB hpiB hBpi (Or.inr rfl) True.intro,
            app_nil' (x :: q), ⟨List.Mem.head D, hl, hi, True.intro⟩, ?_, ?_,
            ⟨hpk, (fun h => nomatch h), True.intro⟩⟩
          · show pick t S ++ [] = fsts (x :: q)
            rw [app_nil', hpk]
          · intro u hu
            have hu' : u ∈ pick t S ++ [] := hu
            rw [app_nil', hpk] at hu'
            exact mem_vs_D t (t :: D) (x :: q) hall (List.Mem.head D) u hu'
      | inr hsplit =>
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
              chainL_head t S (x :: q) [] D rho hct hf hB hpiB hBpi (Or.inl hcov) True.intro,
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
              chain_of_blk3 D (updL rho (x :: q)) p2 hcst' hmore.2 hn.2
            refine ⟨(t, S, x :: q) :: bs,
              chainL_head t S (x :: q) bs D rho hct hf hB hpiB hBpi (Or.inl hcov) hc, ?_,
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

end Found.Pnp370

#print axioms Found.Pnp370.sat_of_asg
#print axioms Found.Pnp370.chain_of_blk3
