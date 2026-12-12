/-
  T330 piece 362. found/Pnp362 -- the multi-block decoder recovers the restriction (route W,
  algorithmic side: twenty-fifth piece toward satisfiability of bounded-depth circuits).

  A block list bs = [(t_1, S_1, pi_1), ...] is a Chain over D from the state a when each block's term
  t_j is the first term of the rest of D not falsified by the current state, its variables
  B_j = pick t_j S_j are free, pi_j writes exactly B_j, and t_j's other variables are assigned.
  The code is a extended by the sigmas sig t_j B_j of all blocks (sigs). Then the decoder of
  Pnp361 run on the code with side information (S_j, pi_j) returns the state a extended by all the
  answers and the list of all block variables (dec_ok), and freeing those variables gives back a
  (dec_rho). So the code with its side information determines the restriction.
    * mem_app_l, mem_app_r, mem_app_inv;
    * Chain, sigs, pis, info, allB;
    * chain_free, chain_pis, sigs_allB;
    * dec_ok, dec_rho.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp361

namespace Found.Pnp362

open Found.Pnp329 (beq_eq)
open Found.Pnp335 (Ext)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (falsT vs Asg)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp351 (updL_out)
open Found.Pnp352 (memB clr mem_of_memB)
open Found.Pnp353 (pick)
open Found.Pnp357 (clr_congr)
open Found.Pnp358 (sig sig_mem)
open Found.Pnp359 (ext_updL_free onL)
open Found.Pnp360 (step_find step_next)
open Found.Pnp361 (updL_app dec dec_cons dec_congr)
open Found.Pnp115 (mem_cons_cases)

theorem mem_app_l {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l1 -> x ∈ l1 ++ l2
  | [], _, h => nomatch h
  | y :: l1, l2, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail y (mem_app_l l1 l2 h')

theorem mem_app_r {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l2 -> x ∈ l1 ++ l2
  | [], _, h => h
  | y :: l1, l2, h => List.Mem.tail y (mem_app_r l1 l2 h)

theorem mem_app_inv {α : Type} {x : α} : forall (l1 l2 : List α), x ∈ l1 ++ l2 -> x ∈ l1 \/ x ∈ l2
  | [], _, h => Or.inr h
  | y :: l1, l2, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact Or.inl (List.Mem.head _)
    | inr h' =>
      cases mem_app_inv l1 l2 h' with
      | inl h1 => exact Or.inl (List.Mem.tail y h1)
      | inr h2 => exact Or.inr h2

abbrev Blocks := List (Term × List Nat × List (Nat × Bool))

/-- The chain of blocks over D from the state a. -/
def Chain : DNF -> (Nat -> Option Bool) -> Blocks -> Prop
  | _, _, [] => True
  | D, a, (t, S, pi) :: bs =>
    Exists fun D1 : DNF => Exists fun D2 : DNF =>
      D = D1 ++ t :: D2 /\ (forall u, u ∈ D1 -> falsT a u = true) /\ Cst t /\
      falsT a t = false /\ (forall v, v ∈ pick t S -> a v = none) /\
      (forall x, x ∈ pi -> x.1 ∈ pick t S) /\ (forall v, v ∈ pick t S -> onL v pi = true) /\
      (forall w, w ∈ vs t -> w ∈ pick t S \/ Asg a w) /\ Chain D2 (updL a pi) bs

/-- The code written on top of the state: the sigmas of all blocks. -/
def sigs : Blocks -> List (Nat × Bool)
  | [] => []
  | (t, S, _) :: bs => sig t (pick t S) ++ sigs bs

/-- All answers. -/
def pis : Blocks -> List (Nat × Bool)
  | [] => []
  | (_, _, pi) :: bs => pi ++ pis bs

/-- The side information. -/
def info : Blocks -> List (List Nat × List (Nat × Bool))
  | [] => []
  | (_, S, pi) :: bs => (S, pi) :: info bs

/-- All block variables. -/
def allB : Blocks -> List Nat
  | [] => []
  | (t, S, _) :: bs => pick t S ++ allB bs

theorem sigs_allB : forall (bs : Blocks) (x : Nat × Bool), x ∈ sigs bs -> x.1 ∈ allB bs
  | [], _, h => nomatch h
  | (t, S, _) :: bs, x, h => by
    cases mem_app_inv _ _ h with
    | inl h1 => exact mem_app_l _ _ (sig_mem t (pick t S) x h1).1
    | inr h2 => exact mem_app_r _ _ (sigs_allB bs x h2)

/-- The block variables are free in the starting state. -/
theorem chain_free : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), Chain D a bs ->
    forall v, v ∈ allB bs -> a v = none
  | [], _, _, _, _, h => nomatch h
  | (t, S, pi) :: bs, D, a, hc, v, hv => by
    obtain ⟨D1, D2, _, _, _, _, hB, hpiB, _, _, hrest⟩ := hc
    cases mem_app_inv _ _ hv with
    | inl h1 => exact hB v h1
    | inr h2 =>
      have h3 : updL a pi v = none := chain_free bs D2 (updL a pi) hrest v h2
      cases e : a v with
      | none => rfl
      | some b =>
        have ex : Ext a (updL a pi) :=
          ext_updL_free a pi a (fun _ _ h => h) (fun x hx => hB x.1 (hpiB x hx))
        rw [ex v b e] at h3; cases h3

/-- Every answer is on a block variable. -/
theorem chain_pis : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), Chain D a bs ->
    forall x, x ∈ pis bs -> x.1 ∈ allB bs
  | [], _, _, _, _, h => nomatch h
  | (t, S, pi) :: bs, D, a, hc, x, hx => by
    obtain ⟨D1, D2, _, _, _, _, _, hpiB, _, _, hrest⟩ := hc
    cases mem_app_inv _ _ hx with
    | inl h1 => exact mem_app_l _ _ (hpiB x h1)
    | inr h2 => exact mem_app_r _ _ (chain_pis bs D2 (updL a pi) hrest x h2)

/-- The decoder returns the state extended by all answers, and all block variables. -/
theorem dec_ok : forall (bs : Blocks) (D : DNF) (a : Nat -> Option Bool), Chain D a bs ->
    (forall w, (dec D (updL a (sigs bs)) (info bs)).1 w = updL a (pis bs) w) /\
    (dec D (updL a (sigs bs)) (info bs)).2 = allB bs
  | [], _, _, _ => And.intro (fun _ => rfl) rfl
  | (t, S, pi) :: bs, D, a, hc => by
    obtain ⟨D1, D2, hD, hD1, hct, hf, hB, hpiB, hBpi, hcov, hrest⟩ := hc
    have hq : forall x, x ∈ sigs bs -> updL a pi x.1 = none := fun x hx =>
      chain_free bs D2 (updL a pi) hrest x.1 (sigs_allB bs x hx)
    have hfind := step_find a t (pick t S) pi (sigs bs) hB hpiB hBpi hq hct hf hcov D1 D2 hD1
    have hnext := step_next a t (pick t S) pi (sigs bs) hBpi hq
    have ih := dec_ok bs D2 (updL a pi) hrest
    have hc2 := dec_congr (info bs) D2
      (updL (clr (updL (updL a (sig t (pick t S))) (sigs bs)) (pick t S)) pi)
      (updL (updL a pi) (sigs bs)) hnext
    show (forall w, (dec D (updL a (sig t (pick t S) ++ sigs bs)) ((S, pi) :: info bs)).1 w =
        updL a (pi ++ pis bs) w) /\
      (dec D (updL a (sig t (pick t S) ++ sigs bs)) ((S, pi) :: info bs)).2 =
        pick t S ++ allB bs
    rw [updL_app (sig t (pick t S)) (sigs bs) a, updL_app pi (pis bs) a, hD,
      dec_cons D1 D2 t _ S pi (info bs) hfind]
    refine And.intro (fun w => ?_) ?_
    · exact (hc2.1 w).trans (ih.1 w)
    · show pick t S ++ _ = pick t S ++ allB bs
      rw [hc2.2, ih.2]

/-- Freeing all block variables in the decoder's state gives back the starting state. -/
theorem dec_rho (bs : Blocks) (D : DNF) (a : Nat -> Option Bool) (hc : Chain D a bs) :
    forall w, clr (dec D (updL a (sigs bs)) (info bs)).1 (dec D (updL a (sigs bs)) (info bs)).2 w
      = a w := by
  intro w
  have ok := dec_ok bs D a hc
  rw [ok.2, clr_congr _ (updL a (pis bs)) ok.1 (allB bs) w]
  show (match memB w (allB bs) with
    | true => none
    | false => updL a (pis bs) w) = a w
  cases e : memB w (allB bs) with
  | true => exact (chain_free bs D a hc w (mem_of_memB w (allB bs) e)).symm
  | false =>
    refine updL_out w (pis bs) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allB bs := by rw [beq_eq w x.1 eb]; exact chain_pis bs D a hc x hx
      rw [Found.Pnp352.memB_of_mem w (allB bs) h1] at e; cases e

end Found.Pnp362

#print axioms Found.Pnp362.mem_app_l
#print axioms Found.Pnp362.mem_app_r
#print axioms Found.Pnp362.mem_app_inv
#print axioms Found.Pnp362.sigs_allB
#print axioms Found.Pnp362.chain_free
#print axioms Found.Pnp362.chain_pis
#print axioms Found.Pnp362.dec_ok
#print axioms Found.Pnp362.dec_rho
