/-
  T330 piece 358. found/Pnp358 -- the block code sets only the block's variables (route W,
  algorithmic side: twenty-first piece toward satisfiability of bounded-depth circuits; in
  Razborov's encoding sigma_j sets exactly the variables queried in block j, to the values that make
  the block's term true, so the sigmas of different blocks touch disjoint sets of variables).

  sgn t v is the sign of the first literal of t on v; sig t B pairs every variable of B with it.
  If t is consistent, a does not falsify t, and every variable of t is in B or assigned by a, then
  a extended by sig t B makes every literal of t true (sig_lits), so t is true and not falsified
  there (sig_true, sig_notF).
    * sgn, sig;
    * sgn_lit, sig_mem, mem_sig, sig_lits, sig_true, sig_notF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp357

namespace Found.Pnp358

open Found.Pnp329 (beq_eq ext)
open Found.Pnp337 (Term evalTerm)
open Found.Pnp339 (litF falsT vs Asg opp)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst updL_val lits_eval lits_notF)
open Found.Pnp351 (notF_lits opp_false updL_out)
open Found.Pnp352 (memB memB_of_mem mem_of_memB vs_mem)
open Found.Pnp115 (beq_self mem_cons_cases)

/-- The sign of the first literal of t on v (true if there is none). -/
def sgn : Term -> Nat -> Bool
  | [], _ => true
  | l :: t, v => match Nat.beq v l.2 with
    | true => l.1
    | false => sgn t v

/-- The block code: every variable of B with its sign in t. -/
def sig (t : Term) : List Nat -> List (Nat × Bool)
  | [] => []
  | v :: B => (v, sgn t v) :: sig t B

theorem sgn_lit (t : Term) (hc : Cst t) : forall (s : Term), (forall m, m ∈ s -> m ∈ t) ->
    forall l, l ∈ s -> sgn s l.2 = l.1
  | [], _, _, h => nomatch h
  | m :: s, hs, l, h => by
    show (match Nat.beq l.2 m.2 with
      | true => m.1
      | false => sgn s l.2) = l.1
    cases e : Nat.beq l.2 m.2 with
    | true => exact hc m l (hs m (List.Mem.head s)) (hs l h) (beq_eq l.2 m.2 e).symm
    | false =>
      cases mem_cons_cases h with
      | inl el => rw [el, beq_self m.2] at e; cases e
      | inr h' => exact sgn_lit t hc s (fun x hx => hs x (List.Mem.tail m hx)) l h'

theorem sig_mem (t : Term) : forall (B : List Nat) (x : Nat × Bool), x ∈ sig t B ->
    x.1 ∈ B /\ x.2 = sgn t x.1
  | [], _, h => nomatch h
  | v :: B, x, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact ⟨List.Mem.head B, rfl⟩
    | inr h' =>
      obtain ⟨h1, h2⟩ := sig_mem t B x h'
      exact ⟨List.Mem.tail v h1, h2⟩

theorem mem_sig (t : Term) : forall (B : List Nat) (v : Nat), v ∈ B -> (v, sgn t v) ∈ sig t B
  | [], _, h => nomatch h
  | u :: B, v, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_sig t B v h')

/-- After the block code every literal of t has its true value. -/
theorem sig_lits (a : Nat -> Option Bool) (t : Term) (B : List Nat) (hc : Cst t)
    (hf : falsT a t = false) (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg a w) :
    forall l, l ∈ t -> updL a (sig t B) l.2 = some l.1 := by
  intro l hl
  have hsg : sgn t l.2 = l.1 := sgn_lit t hc t (fun x hx => hx) l hl
  cases eb : memB l.2 B with
  | true =>
    refine updL_val l.2 l.1 (sig t B) a (fun x hx ex => ?_) (Or.inl ?_)
    · rw [(sig_mem t B x hx).2, ex, hsg]
    · have hm := mem_sig t B l.2 (mem_of_memB l.2 B eb)
      rw [hsg] at hm; exact hm
  | false =>
    rw [updL_out l.2 (sig t B) a (fun x hx => ?_)]
    · cases hcov l.2 (vs_mem t l hl) with
      | inl hb => rw [memB_of_mem l.2 B hb] at eb; cases eb
      | inr ha =>
        obtain ⟨b, hb⟩ := ha
        have hlf : litF a l = false := notF_lits a t hf l hl
        have hlf' : (match a l.2 with
          | none => false
          | some b => opp b l.1) = false := hlf
        rw [hb] at hlf'
        rw [hb, opp_false b l.1 hlf']
    · cases ew : Nat.beq l.2 x.1 with
      | false => rfl
      | true =>
        have hx1 : x.1 ∈ B := (sig_mem t B x hx).1
        rw [← beq_eq l.2 x.1 ew] at hx1
        rw [memB_of_mem l.2 B hx1] at eb; cases eb

theorem sig_true (a : Nat -> Option Bool) (t : Term) (B : List Nat) (hc : Cst t)
    (hf : falsT a t = false) (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg a w) :
    evalTerm (ext (updL a (sig t B))) t = true :=
  lits_eval _ t (sig_lits a t B hc hf hcov)

theorem sig_notF (a : Nat -> Option Bool) (t : Term) (B : List Nat) (hc : Cst t)
    (hf : falsT a t = false) (hcov : forall w, w ∈ vs t -> w ∈ B \/ Asg a w) :
    falsT (updL a (sig t B)) t = false :=
  lits_notF _ t (sig_lits a t B hc hf hcov)

end Found.Pnp358

#print axioms Found.Pnp358.sgn
#print axioms Found.Pnp358.sig
#print axioms Found.Pnp358.sgn_lit
#print axioms Found.Pnp358.sig_mem
#print axioms Found.Pnp358.mem_sig
#print axioms Found.Pnp358.sig_lits
#print axioms Found.Pnp358.sig_true
#print axioms Found.Pnp358.sig_notF
