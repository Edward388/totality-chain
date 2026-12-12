/-
  T330 piece 367. found/Pnp367 -- the block chain of a long path, with its block variables
  (route W, algorithmic side: thirtieth piece toward satisfiability of bounded-depth circuits).

  chain_of_blk2 is Pnp364.chain_of_blk with two more facts: the block variables are exactly the
  variables of the path (allB bs = fsts p), and each lies in a term of D. With nf_dist (the
  variables of an NF path are distinct) and Pnp366.code_stars: if every variable of D is below n,
  a restriction vector with l stars and a path of length s give a code with l - s stars
  (path_code).
    * nf_dist, mem_vs_D;
    * chain_of_blk2, path_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp366

namespace Found.Pnp367

open Found.Pnp329 (beq_eq)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp343 (NF nf_free nf_head)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp353 (pick)
open Found.Pnp356 (BlkF)
open Found.Pnp362 (Blocks pis allB sigs info mem_app_inv)
open Found.Pnp363 (ChainL)
open Found.Pnp364 (fsts mem_fsts fsts_mem fsts_len asg_updL nf_app app_nil' Sz sz_mono one_block
  chainL_skip chainL_head)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (stars DistV fsts_app code_stars)
open Found.Pnp115 (mem_cons_cases)

/-- The variables of an NF path are distinct. -/
theorem nf_dist : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool), NF rho p -> DistV (fsts p)
  | [], _, _ => True.intro
  | (v, b) :: p, rho, h => by
    refine And.intro (fun u hu => ?_) (nf_dist p (Found.Pnp327.upd rho v b) h.2)
    cases e : Nat.beq u v with
    | false => rfl
    | true =>
      obtain ⟨x, hx, ex⟩ := fsts_mem p u hu
      exact False.elim (nf_head rho v b p h x hx (ex.trans (beq_eq u v e)))

theorem mem_vs_D (t : Term) (D : DNF) (p1 : List (Nat × Bool)) (hm : forall x, x ∈ p1 -> x.1 ∈ vs t)
    (ht : t ∈ D) : forall u, u ∈ fsts p1 -> Exists fun t' : Term => t' ∈ D /\ u ∈ vs t' := by
  intro u hu
  obtain ⟨x, hx, ex⟩ := fsts_mem p1 u hu
  exact ⟨t, ht, by rw [← ex]; exact hm x hx⟩

theorem chain_of_blk2 : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
    (forall t, t ∈ D -> Cst t) -> BlkF D rho p -> NF rho p ->
    Exists fun bs : Blocks => ChainL D rho bs /\ pis bs = p /\ Sz D bs /\ allB bs = fsts p /\
      (forall u, u ∈ allB bs -> Exists fun t : Term => t ∈ D /\ u ∈ vs t)
  | [], _, p, _, hb, _ => by
    have hp : p = [] := hb
    refine ⟨[], True.intro, hp.symm, True.intro, by rw [hp]; rfl, fun u hu => nomatch hu⟩
  | t :: D, rho, p, hcst, hb, hnf => by
    have hcst' : forall u, u ∈ D -> Cst u := fun u hu => hcst u (List.Mem.tail t hu)
    have hsub : forall u, u ∈ D -> u ∈ t :: D := fun u hu => List.Mem.tail t hu
    cases hb with
    | inl hskip =>
      obtain ⟨bs, hc, hp, hs, ha, hv⟩ := chain_of_blk2 D rho p hcst' hskip.2 hnf
      refine ⟨bs, chainL_skip t D rho hskip.1 bs hc, hp, sz_mono D (t :: D) hsub bs hs, ha,
        fun u hu => ?_⟩
      obtain ⟨t', ht', hu'⟩ := hv u hu
      exact ⟨t', List.Mem.tail t ht', hu'⟩
    | inr hblk =>
      obtain ⟨hf, hcase⟩ := hblk
      have hct : Cst t := hcst t (List.Mem.head D)
      cases hcase with
      | inl hall =>
        obtain ⟨S, hpk, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho p hall hnf
        refine ⟨[(t, S, p)], chainL_head t S p [] D rho hct hf hB hpiB hBpi (Or.inr rfl) True.intro,
          app_nil' p, ⟨List.Mem.head D, hl, hi, True.intro⟩, ?_, ?_⟩
        · show pick t S ++ [] = fsts p
          rw [app_nil', hpk]
        · intro u hu
          have hu' : u ∈ pick t S ++ [] := hu
          rw [app_nil', hpk] at hu'
          exact mem_vs_D t (t :: D) p hall (List.Mem.head D) u hu'
      | inr hsplit =>
        obtain ⟨p1, p2, ep, hm, hasg, hrest⟩ := hsplit
        have hnf' : NF rho (p1 ++ p2) := by rw [← ep]; exact hnf
        have hn := nf_app p1 p2 rho hnf'
        obtain ⟨S, hpk, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho p1 hm hn.1
        have hcov : forall w, w ∈ vs t -> w ∈ pick t S \/ Asg rho w := fun w hw => by
          cases asg_updL rho p1 w (hasg w hw) with
          | inl ho =>
            obtain ⟨x, hx, ex⟩ := Found.Pnp359.onL_true w p1 ho
            rw [← ex]; exact Or.inl (hpiB x hx)
          | inr ha => exact Or.inr ha
        cases hrest with
        | inl hp2 =>
          refine ⟨[(t, S, p1)], chainL_head t S p1 [] D rho hct hf hB hpiB hBpi (Or.inl hcov) True.intro,
            ?_, ⟨List.Mem.head D, hl, hi, True.intro⟩, ?_, ?_⟩
          · rw [ep, hp2]; rfl
          · show pick t S ++ [] = fsts p
            rw [app_nil', hpk, ep, hp2, app_nil']
          · intro u hu
            have hu' : u ∈ pick t S ++ [] := hu
            rw [app_nil', hpk] at hu'
            exact mem_vs_D t (t :: D) p1 hm (List.Mem.head D) u hu'
        | inr hmore =>
          obtain ⟨bs, hc, hp, hs, ha, hv⟩ := chain_of_blk2 D (updL rho p1) p2 hcst' hmore.2 hn.2
          refine ⟨(t, S, p1) :: bs,
            chainL_head t S p1 bs D rho hct hf hB hpiB hBpi (Or.inl hcov) hc, ?_,
            ⟨List.Mem.head D, hl, hi, sz_mono D (t :: D) hsub bs hs⟩, ?_, ?_⟩
          · show p1 ++ pis bs = p
            rw [hp, ep]
          · show pick t S ++ allB bs = fsts p
            rw [hpk, ha, ep, fsts_app]
          · intro u hu
            cases mem_app_inv _ _ hu with
            | inl h1 =>
              rw [hpk] at h1
              exact mem_vs_D t (t :: D) p1 hm (List.Mem.head D) u h1
            | inr h2 =>
              obtain ⟨t', ht', hu'⟩ := hv u h2
              exact ⟨t', List.Mem.tail t ht', hu'⟩

/-- A long path of a restriction vector with l stars gives a code with l - s stars. -/
theorem path_code (D : DNF) (n : Nat) (v : List (Option Bool)) (hv : v.length = n)
    (p : List (Nat × Bool)) (hcst : forall t, t ∈ D -> Cst t)
    (hn : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (hb : BlkF D (get v) p) (hnf : NF (get v) p) :
    Exists fun bs : Blocks => ChainL D (get v) bs /\ pis bs = p /\ Sz D bs /\
      (forall u, u ∈ allB bs -> u < n) /\
      stars (vecFrom (updL (get v) (sigs bs)) 0 n) + p.length = stars v := by
  obtain ⟨bs, hc, hp, hs, ha, hvs⟩ := chain_of_blk2 D (get v) p hcst hb hnf
  have hlt : forall u, u ∈ allB bs -> u < n := fun u hu => by
    obtain ⟨t, ht, hut⟩ := hvs u hu
    exact hn t ht u hut
  refine ⟨bs, hc, hp, hs, hlt, ?_⟩
  have hfree : forall u, u ∈ allB bs -> get v u = none := fun u hu => by
    rw [ha] at hu
    obtain ⟨x, hx, ex⟩ := fsts_mem p u hu
    rw [← ex]; exact nf_free p (get v) hnf x hx
  have hd : DistV (allB bs) := by rw [ha]; exact nf_dist p (get v) hnf
  have e := code_stars v n hv bs hd hfree hlt
  rw [ha, fsts_len] at e
  exact e

end Found.Pnp367

#print axioms Found.Pnp367.nf_dist
#print axioms Found.Pnp367.mem_vs_D
#print axioms Found.Pnp367.chain_of_blk2
#print axioms Found.Pnp367.path_code
