/-
  T330 piece 364. found/Pnp364 -- a path of the canonical tree gives a decodable chain of blocks
  (route W, algorithmic side: twenty-seventh piece toward satisfiability of bounded-depth circuits).

  From the full block structure BlkF of a path p (Pnp356) whose variables are free and distinct
  (Pnp343.NF), and a DNF of consistent terms, we build a block list bs with ChainL D rho bs
  (Pnp363), all answers pis bs = p, and sizes Sz: each block's term is in D, its position list S has
  one entry per answer, and every position is inside the term. The block variables of a block are
  the variables of its answers (fsts), and S is given by Pnp353.code_pos.
    * fsts, mem_fsts, fsts_mem, onL_mem, asg_updL, nf_app, app_nil';
    * Sz, sz_mono;
    * one_block, chainL_skip, chainL_head, chain_of_blk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp363

namespace Found.Pnp364

open Found.Pnp327 (upd)
open Found.Pnp329 (beq_eq)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp343 (NF nf_free)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp351 (updL_out)
open Found.Pnp353 (pick code_pos)
open Found.Pnp356 (BlkF)
open Found.Pnp359 (onL onL_false)
open Found.Pnp362 (Blocks pis)
open Found.Pnp363 (ChainL)
open Found.Pnp115 (mem_cons_cases beq_self)

/-- The variables of a list of answers. -/
def fsts : List (Nat × Bool) -> List Nat
  | [] => []
  | x :: p => x.1 :: fsts p

theorem mem_fsts : forall (p : List (Nat × Bool)) (x : Nat × Bool), x ∈ p -> x.1 ∈ fsts p
  | [], _, h => nomatch h
  | y :: p, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_fsts p x h')

theorem fsts_mem : forall (p : List (Nat × Bool)) (v : Nat), v ∈ fsts p ->
    Exists fun x : Nat × Bool => x ∈ p /\ x.1 = v
  | [], _, h => nomatch h
  | y :: p, v, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨y, List.Mem.head p, e.symm⟩
    | inr h' =>
      obtain ⟨x, hx, ex⟩ := fsts_mem p v h'
      exact ⟨x, List.Mem.tail y hx, ex⟩

theorem fsts_len : forall p : List (Nat × Bool), (fsts p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (fsts_len p)

theorem onL_mem : forall (p : List (Nat × Bool)) (x : Nat × Bool), x ∈ p -> onL x.1 p = true
  | [], _, h => nomatch h
  | y :: p, x, h => by
    show (Nat.beq x.1 y.1 || onL x.1 p) = true
    cases mem_cons_cases h with
    | inl e => rw [e, beq_self y.1]; rfl
    | inr h' => rw [onL_mem p x h']; cases Nat.beq x.1 y.1 <;> rfl

/-- A variable assigned after writing q is written by q or was assigned before. -/
theorem asg_updL (a : Nat -> Option Bool) (q : List (Nat × Bool)) (w : Nat)
    (h : Asg (updL a q) w) : onL w q = true \/ Asg a w := by
  cases e : onL w q with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨b, hb⟩ := h
    rw [updL_out w q a (onL_false w q e)] at hb
    exact Or.inr ⟨b, hb⟩

theorem nf_app : forall (p1 p2 : List (Nat × Bool)) (rho : Nat -> Option Bool),
    NF rho (p1 ++ p2) -> NF rho p1 /\ NF (updL rho p1) p2
  | [], _, _, h => And.intro True.intro h
  | (v, b) :: p1, p2, rho, h => by
    have h' : rho v = none /\ NF (upd rho v b) (p1 ++ p2) := h
    have ih := nf_app p1 p2 (upd rho v b) h'.2
    exact And.intro (And.intro h'.1 ih.1) ih.2

theorem app_nil' {α : Type} : forall l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (app_nil' l)

/-- Sizes of the blocks: term in D, one position per answer, positions inside the term. -/
def Sz (D : DNF) : Blocks -> Prop
  | [] => True
  | (t, S, pi) :: bs => t ∈ D /\ S.length = pi.length /\ (forall i, i ∈ S -> i < t.length) /\ Sz D bs

theorem sz_mono (D D' : DNF) (h : forall t, t ∈ D -> t ∈ D') : forall bs : Blocks, Sz D bs -> Sz D' bs
  | [], _ => True.intro
  | (_, _, _) :: bs, hs => ⟨h _ hs.1, hs.2.1, hs.2.2.1, sz_mono D D' h bs hs.2.2.2⟩

/-- One block from the answers p1 of a term t not falsified by rho. -/
theorem one_block (t : Term) (rho : Nat -> Option Bool) (p1 : List (Nat × Bool))
    (hm : forall x, x ∈ p1 -> x.1 ∈ vs t) (hnf : NF rho p1) :
    Exists fun S : List Nat => pick t S = fsts p1 /\ S.length = p1.length /\
      (forall i, i ∈ S -> i < t.length) /\ (forall v, v ∈ pick t S -> rho v = none) /\
      (forall x, x ∈ p1 -> x.1 ∈ pick t S) /\ (forall v, v ∈ pick t S -> onL v p1 = true) := by
  have hB : forall v, v ∈ fsts p1 -> v ∈ vs t := fun v hv => by
    obtain ⟨x, hx, ex⟩ := fsts_mem p1 v hv
    rw [← ex]; exact hm x hx
  obtain ⟨S, hl, hi, hp⟩ := code_pos t (fsts p1) hB
  refine ⟨S, hp, hl.trans (fsts_len p1), hi, ?_, ?_, ?_⟩
  · intro v hv
    rw [hp] at hv
    obtain ⟨x, hx, ex⟩ := fsts_mem p1 v hv
    rw [← ex]; exact nf_free p1 rho hnf x hx
  · intro x hx; rw [hp]; exact mem_fsts p1 x hx
  · intro v hv
    rw [hp] at hv
    obtain ⟨x, hx, ex⟩ := fsts_mem p1 v hv
    rw [← ex]; exact onL_mem p1 x hx

/-- A skipped term (falsified by rho) joins the prefix of the first block. -/
theorem chainL_skip (t : Term) (D : DNF) (rho : Nat -> Option Bool) (hft : falsT rho t = true) :
    forall bs : Blocks, ChainL D rho bs -> ChainL (t :: D) rho bs
  | [], _ => True.intro
  | (t', S, pi) :: bs, hc => by
    obtain ⟨D1, D2, hD, hD1, rest⟩ := hc
    refine ⟨t :: D1, D2, ?_, ?_, rest⟩
    · rw [hD]; rfl
    · intro u hu
      cases mem_cons_cases hu with
      | inl e => rw [e]; exact hft
      | inr hu' => exact hD1 u hu'

/-- The first block of a chain whose term is the head of the DNF. -/
theorem chainL_head (t : Term) (S : List Nat) (pi : List (Nat × Bool)) (bs : Blocks) (D : DNF)
    (rho : Nat -> Option Bool) (hct : Cst t) (hf : falsT rho t = false)
    (hB : forall v, v ∈ pick t S -> rho v = none) (hpiB : forall x, x ∈ pi -> x.1 ∈ pick t S)
    (hBpi : forall v, v ∈ pick t S -> onL v pi = true)
    (hcov : (forall w, w ∈ vs t -> w ∈ pick t S \/ Asg rho w) \/ bs = [])
    (hrest : ChainL D (updL rho pi) bs) : ChainL (t :: D) rho ((t, S, pi) :: bs) :=
  Exists.intro [] (Exists.intro D (And.intro rfl (And.intro (fun _ hu => nomatch hu)
    (And.intro hct (And.intro hf (And.intro hB (And.intro hpiB (And.intro hBpi
      (And.intro hcov hrest)))))))))

/-- A path with the full block structure and free distinct variables gives a decodable chain. -/
theorem chain_of_blk : forall (D : DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)),
    (forall t, t ∈ D -> Cst t) -> BlkF D rho p -> NF rho p ->
    Exists fun bs : Blocks => ChainL D rho bs /\ pis bs = p /\ Sz D bs
  | [], _, p, _, hb, _ => by
    have hp : p = [] := hb
    exact ⟨[], True.intro, hp.symm, True.intro⟩
  | t :: D, rho, p, hcst, hb, hnf => by
    have hcst' : forall u, u ∈ D -> Cst u := fun u hu => hcst u (List.Mem.tail t hu)
    have hsub : forall u, u ∈ D -> u ∈ t :: D := fun u hu => List.Mem.tail t hu
    cases hb with
    | inl hskip =>
      obtain ⟨bs, hc, hp, hs⟩ := chain_of_blk D rho p hcst' hskip.2 hnf
      exact ⟨bs, chainL_skip t D rho hskip.1 bs hc, hp, sz_mono D (t :: D) hsub bs hs⟩
    | inr hblk =>
      obtain ⟨hf, hcase⟩ := hblk
      have hct : Cst t := hcst t (List.Mem.head D)
      cases hcase with
      | inl hall =>
        obtain ⟨S, _, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho p hall hnf
        refine ⟨[(t, S, p)], ?_, app_nil' p, ⟨List.Mem.head D, hl, hi, True.intro⟩⟩
        exact chainL_head t S p [] D rho hct hf hB hpiB hBpi (Or.inr rfl) True.intro
      | inr hsplit =>
        obtain ⟨p1, p2, ep, hm, hasg, hrest⟩ := hsplit
        rw [ep] at hnf
        have hn := nf_app p1 p2 rho hnf
        obtain ⟨S, hpk, hl, hi, hB, hpiB, hBpi⟩ := one_block t rho p1 hm hn.1
        have hcov : forall w, w ∈ vs t -> w ∈ pick t S \/ Asg rho w := fun w hw => by
          cases asg_updL rho p1 w (hasg w hw) with
          | inl ho =>
            obtain ⟨x, hx, ex⟩ := Found.Pnp359.onL_true w p1 ho
            rw [← ex]; exact Or.inl (hpiB x hx)
          | inr ha => exact Or.inr ha
        cases hrest with
        | inl hp2 =>
          refine ⟨[(t, S, p1)], ?_, ?_, ⟨List.Mem.head D, hl, hi, True.intro⟩⟩
          · exact chainL_head t S p1 [] D rho hct hf hB hpiB hBpi (Or.inl hcov) True.intro
          · rw [ep, hp2]; rfl
        | inr hmore =>
          obtain ⟨bs, hc, hp, hs⟩ := chain_of_blk D (updL rho p1) p2 hcst' hmore.2 hn.2
          refine ⟨(t, S, p1) :: bs, ?_, ?_, ⟨List.Mem.head D, hl, hi, sz_mono D (t :: D) hsub bs hs⟩⟩
          · exact chainL_head t S p1 bs D rho hct hf hB hpiB hBpi (Or.inl hcov) hc
          · show p1 ++ pis bs = p
            rw [hp, ep]

end Found.Pnp364

#print axioms Found.Pnp364.mem_fsts
#print axioms Found.Pnp364.fsts_mem
#print axioms Found.Pnp364.fsts_len
#print axioms Found.Pnp364.onL_mem
#print axioms Found.Pnp364.asg_updL
#print axioms Found.Pnp364.nf_app
#print axioms Found.Pnp364.app_nil'
#print axioms Found.Pnp364.sz_mono
#print axioms Found.Pnp364.one_block
#print axioms Found.Pnp364.chainL_skip
#print axioms Found.Pnp364.chainL_head
#print axioms Found.Pnp364.chain_of_blk
