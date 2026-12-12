/-
  T330 piece 521. found/Pnp521 -- normalizing a CNF to clauses with distinct variables (route W,
  algorithmic side: the region constraints and the bottom formulas after the last level may repeat
  a variable in a clause; the branching search of Pnp335 needs clauses with distinct variables).

  nrmC c drops a literal whose variable occurs again later with the same sign and returns none when
  a variable occurs with both signs (the clause is always true). nrmF keeps the normalized clauses
  and drops the always true ones. The value of the CNF does not change (nrmF_ev), every clause has
  distinct variables (nrmF_dist), its literals come from the original clauses (nrmF_mem), so
  widths and variable bounds carry over (nrmF_len, nrmF_vb).
    * hasV, insS, ins, nrmC, nrmF;
    * hasV_none, hasV_some, lit_mem, or_true', Good, ins_good, nrmC_good, nrmF_ev, nrmF_all,
      nrmF_dist, nrmF_mem, nrmF_len, nrmF_vb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp520

namespace Found.Pnp521

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp328 (Dist VB)
open Found.Pnp329 (beq_eq)

/-- The sign of the first literal on v. -/
def hasV (v : Nat) : Clause -> Option Bool
  | [] => none
  | l :: c => match Nat.beq l.2 v with
    | true => some l.1
    | false => hasV v c

/-- A literal whose variable is already in acc with sign s. -/
def insS (acc : Clause) : Bool -> Bool -> Option Clause
  | true, true => some acc
  | false, false => some acc
  | true, false => none
  | false, true => none

/-- Insert a literal into a normalized clause (none: always true). -/
def ins (l : Lit) : Option Clause -> Option Clause
  | none => none
  | some acc => match hasV l.2 acc with
    | none => some (l :: acc)
    | some s => insS acc s l.1

def nrmC : Clause -> Option Clause
  | [] => some []
  | l :: c => ins l (nrmC c)

def nrmF : CNF -> CNF
  | [] => []
  | c :: F => match nrmC c with
    | none => nrmF F
    | some c' => c' :: nrmF F

theorem hasV_none (v : Nat) : forall c : Clause, hasV v c = none -> forall m, m ∈ c -> Nat.beq m.2 v = false
  | [], _, _, hm => by cases hm
  | l :: c, h, m, hm => by
    cases e : Nat.beq l.2 v with
    | true =>
      have h' : (match Nat.beq l.2 v with | true => some l.1 | false => hasV v c) = none := h
      rw [e] at h'
      cases h'
    | false =>
      have h' : (match Nat.beq l.2 v with | true => some l.1 | false => hasV v c) = none := h
      rw [e] at h'
      cases hm with
      | head => exact e
      | tail _ hm2 => exact hasV_none v c h' m hm2

theorem hasV_some (v : Nat) (s : Bool) : forall c : Clause, hasV v c = some s -> (s, v) ∈ c
  | [], h => by cases h
  | l :: c, h => by
    cases e : Nat.beq l.2 v with
    | true =>
      have h' : (match Nat.beq l.2 v with | true => some l.1 | false => hasV v c) = some s := h
      rw [e] at h'
      cases h'
      have ev : l.2 = v := beq_eq _ _ e
      rw [<- ev]
      exact List.Mem.head c
    | false =>
      have h' : (match Nat.beq l.2 v with | true => some l.1 | false => hasV v c) = some s := h
      rw [e] at h'
      exact List.Mem.tail l (hasV_some v s c h')

/-- A true literal of a clause makes it true. -/
theorem lit_mem (a : Nat -> Bool) (l : Lit) (h : evalLit a l = true) : forall c : Clause, l ∈ c -> evalClause a c = true
  | [], hm => by cases hm
  | l' :: c, hm => by
    cases hm with
    | head => show (evalLit a l || evalClause a c) = true; rw [h]; rfl
    | tail _ hm2 =>
      show (evalLit a l' || evalClause a c) = true
      rw [lit_mem a l h c hm2]
      cases evalLit a l' with
      | true => rfl
      | false => rfl

theorem or_true' : forall x : Bool, (x || true) = true
  | true => rfl
  | false => rfl

/-- The invariant of a normalized clause acc for the clause c. -/
def Good (c : Clause) : Option Clause -> Prop
  | none => forall a : Nat -> Bool, evalClause a c = true
  | some acc => (forall a : Nat -> Bool, evalClause a acc = evalClause a c) /\ Dist acc /\
      (forall m, m ∈ acc -> m ∈ c) /\ acc.length <= c.length

theorem ins_good (l : Lit) (c : Clause) : forall o : Option Clause, Good c o -> Good (l :: c) (ins l o)
  | none, h => fun a => by
    show (evalLit a l || evalClause a c) = true
    rw [h a]
    exact or_true' _
  | some acc, h => by
    obtain ⟨hev, hd, hm, hlen⟩ := h
    cases e : hasV l.2 acc with
    | none =>
      have g : ins l (some acc) = some (l :: acc) := by
        show (match hasV l.2 acc with
          | none => some (l :: acc)
          | some s => insS acc s l.1) = _
        rw [e]
      rw [g]
      refine And.intro (fun a => ?_) (And.intro (And.intro (hasV_none l.2 acc e) hd)
        (And.intro (fun m hm' => ?_) (Nat.succ_le_succ hlen)))
      · show (evalLit a l || evalClause a acc) = (evalLit a l || evalClause a c)
        rw [hev a]
      · cases hm' with
        | head => exact List.Mem.head c
        | tail _ h2 => exact List.Mem.tail l (hm m h2)
    | some s =>
      have hs : (s, l.2) ∈ acc := hasV_some l.2 s acc e
      have key : forall o : Option Clause, insS acc s l.1 = o -> ins l (some acc) = o := fun o ho => by
        show (match hasV l.2 acc with
          | none => some (l :: acc)
          | some s => insS acc s l.1) = o
        rw [e]
        exact ho
      cases l with
      | mk sg v =>
        cases s with
        | true =>
          cases sg with
          | true =>
            rw [key (some acc) rfl]
            refine And.intro (fun a => ?_) (And.intro hd (And.intro (fun m hm' => List.Mem.tail _ (hm m hm'))
              (Nat.le_trans hlen (Nat.le_succ _))))
            show evalClause a acc = (a v || evalClause a c)
            rw [<- hev a]
            cases ea : a v with
            | false => rfl
            | true =>
              exact lit_mem a (true, v) ea acc hs
          | false =>
            rw [key none rfl]
            intro a
            show (!(a v) || evalClause a c) = true
            rw [<- hev a]
            cases ea : a v with
            | false => rfl
            | true => rw [lit_mem a (true, v) ea acc hs]; rfl
        | false =>
          cases sg with
          | false =>
            rw [key (some acc) rfl]
            refine And.intro (fun a => ?_) (And.intro hd (And.intro (fun m hm' => List.Mem.tail _ (hm m hm'))
              (Nat.le_trans hlen (Nat.le_succ _))))
            show evalClause a acc = (!(a v) || evalClause a c)
            rw [<- hev a]
            cases ea : a v with
            | true => rfl
            | false =>
              have el : evalLit a (false, v) = true := by show (!(a v)) = true; rw [ea]; rfl
              rw [lit_mem a (false, v) el acc hs]
              rfl
          | true =>
            rw [key none rfl]
            intro a
            show (a v || evalClause a c) = true
            rw [<- hev a]
            cases ea : a v with
            | true => rfl
            | false =>
              have el : evalLit a (false, v) = true := by show (!(a v)) = true; rw [ea]; rfl
              rw [lit_mem a (false, v) el acc hs]
              rfl

theorem nrmC_good : forall c : Clause, Good c (nrmC c)
  | [] => And.intro (fun _ => rfl) (And.intro True.intro (And.intro (fun _ h => h) (Nat.le_refl 0)))
  | l :: c => ins_good l c (nrmC c) (nrmC_good c)

theorem nrmF_ev (a : Nat -> Bool) : forall F : CNF, evalCNF a (nrmF F) = evalCNF a F
  | [] => rfl
  | c :: F => by
    have g := nrmC_good c
    cases e : nrmC c with
    | none =>
      rw [e] at g
      show evalCNF a (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) = (evalClause a c && evalCNF a F)
      rw [e, g a, nrmF_ev a F]
      rfl
    | some c' =>
      rw [e] at g
      show evalCNF a (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) = (evalClause a c && evalCNF a F)
      rw [e]
      show (evalClause a c' && evalCNF a (nrmF F)) = _
      rw [g.1 a, nrmF_ev a F]

theorem nrmF_all (Q : Clause -> Prop) (hQ : forall c c', Good c (some c') -> Q c') :
    forall F : CNF, forall c', c' ∈ nrmF F -> Exists fun c => c ∈ F /\ Q c'
  | [], _, h => by cases h
  | c :: F, c', h => by
    have g := nrmC_good c
    cases e : nrmC c with
    | none =>
      have h' : c' ∈ (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) := h
      rw [e] at h'
      obtain ⟨c0, h0, q⟩ := nrmF_all Q hQ F c' h'
      exact ⟨c0, List.Mem.tail c h0, q⟩
    | some c1 =>
      rw [e] at g
      have h' : c' ∈ (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) := h
      rw [e] at h'
      cases h' with
      | head => exact ⟨c, List.Mem.head F, hQ c _ g⟩
      | tail _ h2 =>
        obtain ⟨c0, h0, q⟩ := nrmF_all Q hQ F c' h2
        exact ⟨c0, List.Mem.tail c h0, q⟩

theorem nrmF_dist (F : CNF) : forall c', c' ∈ nrmF F -> Dist c' := fun c' h =>
  (nrmF_all Dist (fun _ _ g => g.2.1) F c' h).elim (fun _ q => q.2)

/-- Every normalized clause has its literals in some original clause. -/
theorem nrmF_mem : forall (F : CNF) (c' : Clause), c' ∈ nrmF F ->
    Exists fun c => c ∈ F /\ (forall m, m ∈ c' -> m ∈ c) /\ c'.length <= c.length
  | [], _, h => by cases h
  | c :: F, c', h => by
    have g := nrmC_good c
    cases e : nrmC c with
    | none =>
      have h' : c' ∈ (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) := h
      rw [e] at h'
      obtain ⟨c0, h0, q⟩ := nrmF_mem F c' h'
      exact ⟨c0, List.Mem.tail c h0, q⟩
    | some c1 =>
      rw [e] at g
      have h' : c' ∈ (match nrmC c with | none => nrmF F | some c' => c' :: nrmF F) := h
      rw [e] at h'
      cases h' with
      | head => exact ⟨c, List.Mem.head F, g.2.2.1, g.2.2.2⟩
      | tail _ h2 =>
        obtain ⟨c0, h0, q⟩ := nrmF_mem F c' h2
        exact ⟨c0, List.Mem.tail c h0, q⟩

theorem nrmF_len (w : Nat) (F : CNF) (hF : forall c, c ∈ F -> c.length <= w) :
    forall c', c' ∈ nrmF F -> c'.length <= w := fun c' h => by
  obtain ⟨c, hc, _, hl⟩ := nrmF_mem F c' h
  exact Nat.le_trans hl (hF c hc)

theorem nrmF_vb (n : Nat) (F : CNF) (hF : forall c, c ∈ F -> VB n c) : forall c', c' ∈ nrmF F -> VB n c' :=
  fun c' h => by
    obtain ⟨c, hc, hm, _⟩ := nrmF_mem F c' h
    exact fun m hm' => hF c hc m (hm m hm')

end Found.Pnp521

#print axioms Found.Pnp521.hasV_none
#print axioms Found.Pnp521.hasV_some
#print axioms Found.Pnp521.lit_mem
#print axioms Found.Pnp521.or_true'
#print axioms Found.Pnp521.ins_good
#print axioms Found.Pnp521.nrmC_good
#print axioms Found.Pnp521.nrmF_ev
#print axioms Found.Pnp521.nrmF_all
#print axioms Found.Pnp521.nrmF_dist
#print axioms Found.Pnp521.nrmF_mem
#print axioms Found.Pnp521.nrmF_len
#print axioms Found.Pnp521.nrmF_vb
