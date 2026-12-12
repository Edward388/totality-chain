/-
  T330 piece 350. found/Pnp350 -- the code's assignment makes the block's term true (route W,
  algorithmic side: thirteenth piece toward satisfiability of bounded-depth circuits; Razborov's
  code replaces the answers of a block by the values sigma that satisfy the block's term).

  trueL t lists, for every literal of t, its variable with the value that makes the literal true.
  A consistent term (no variable with both signs, Cst) is made true by rho extended by trueL t, and
  is not falsified there (cst_true, cst_not_fals). The core is updL_val: the value of a variable
  after updL is the one given by every pair of the list for it.
    * trueL, Cst;
    * updL_val, mem_trueL, trueL_mem, cst_lits, lits_eval, lits_notF, cst_true, cst_not_fals.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp349

namespace Found.Pnp350

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (beq_eq ext)
open Found.Pnp337 (Term evalTerm)
open Found.Pnp339 (litF falsT)
open Found.Pnp344 (updL)
open Found.Pnp115 (beq_self mem_cons_cases)

/-- The values that make every literal of t true. -/
def trueL : Term -> List (Nat × Bool)
  | [] => []
  | l :: t => (l.2, l.1) :: trueL t

/-- No variable occurs in t with both signs. -/
def Cst (t : Term) : Prop := forall l l', l ∈ t -> l' ∈ t -> l.2 = l'.2 -> l.1 = l'.1

theorem updL_val (v : Nat) (b : Bool) : forall (p : List (Nat × Bool)) (rho : Nat -> Option Bool),
    (forall x, x ∈ p -> x.1 = v -> x.2 = b) -> ((v, b) ∈ p \/ rho v = some b) ->
    updL rho p v = some b
  | [], _, _, h => by
    cases h with
    | inl hm => exact nomatch hm
    | inr e => exact e
  | (w, c) :: p, rho, hp, h => by
    refine updL_val v b p (upd rho w c) (fun x hx => hp x (List.Mem.tail _ hx)) ?_
    cases h with
    | inl hm =>
      cases mem_cons_cases hm with
      | inl e =>
        refine Or.inr ?_
        have e1 : v = w := congrArg Prod.fst e
        have e2 : b = c := congrArg Prod.snd e
        rw [e1, e2]; exact upd_same rho w c
      | inr hm' => exact Or.inl hm'
    | inr e =>
      refine Or.inr ?_
      cases eb : Nat.beq v w with
      | true =>
        have ev : v = w := beq_eq v w eb
        have ec : c = b := hp (w, c) (List.Mem.head _) ev.symm
        rw [ev, ← ec]; exact upd_same rho w c
      | false => rw [upd_other rho w v c eb]; exact e

theorem mem_trueL : forall (t : Term) (l : Bool × Nat), l ∈ t -> (l.2, l.1) ∈ trueL t
  | [], _, h => nomatch h
  | m :: t, l, h => by
    cases mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_trueL t l h')

theorem trueL_mem : forall (t : Term) (x : Nat × Bool), x ∈ trueL t ->
    Exists fun l : Bool × Nat => l ∈ t /\ x = (l.2, l.1)
  | [], _, h => nomatch h
  | m :: t, x, h => by
    cases mem_cons_cases h with
    | inl e => exact ⟨m, List.Mem.head _, e⟩
    | inr h' =>
      obtain ⟨l, hl, e⟩ := trueL_mem t x h'
      exact ⟨l, List.Mem.tail _ hl, e⟩

/-- After rho is extended by trueL t, every literal of a consistent t has its true value. -/
theorem cst_lits (t : Term) (hc : Cst t) (rho : Nat -> Option Bool) :
    forall l, l ∈ t -> updL rho (trueL t) l.2 = some l.1 := by
  intro l hl
  refine updL_val l.2 l.1 (trueL t) rho (fun x hx ev => ?_) (Or.inl (mem_trueL t l hl))
  obtain ⟨m, hm, e⟩ := trueL_mem t x hx
  rw [e] at ev ⊢
  exact hc m l hm hl ev

theorem lits_eval (r : Nat -> Option Bool) : forall t : Term,
    (forall l, l ∈ t -> r l.2 = some l.1) -> evalTerm (ext r) t = true
  | [], _ => rfl
  | l :: t, h => by
    show (Found.RootComp.evalLit (ext r) l && evalTerm (ext r) t) = true
    have hl : Found.RootComp.evalLit (ext r) l = true := by
      show (match l.1 with
        | true => ext r l.2
        | false => !(ext r l.2)) = true
      have e : ext r l.2 = l.1 := by
        show (match r l.2 with | some b => b | none => false) = l.1
        rw [h l (List.Mem.head t)]
      rw [e]
      cases l.1 with
      | true => rfl
      | false => rfl
    rw [hl, lits_eval r t (fun m hm => h m (List.Mem.tail l hm))]
    rfl

theorem lits_notF (r : Nat -> Option Bool) : forall t : Term,
    (forall l, l ∈ t -> r l.2 = some l.1) -> falsT r t = false
  | [], _ => rfl
  | l :: t, h => by
    show (litF r l || falsT r t) = false
    have hl : litF r l = false := by
      show (match r l.2 with
        | none => false
        | some b => Found.Pnp339.opp b l.1) = false
      rw [h l (List.Mem.head t)]
      cases l.1 with
      | true => rfl
      | false => rfl
    rw [hl, lits_notF r t (fun m hm => h m (List.Mem.tail l hm))]
    rfl

theorem cst_true (t : Term) (hc : Cst t) (rho : Nat -> Option Bool) :
    evalTerm (ext (updL rho (trueL t))) t = true :=
  lits_eval _ t (cst_lits t hc rho)

theorem cst_not_fals (t : Term) (hc : Cst t) (rho : Nat -> Option Bool) :
    falsT (updL rho (trueL t)) t = false :=
  lits_notF _ t (cst_lits t hc rho)

end Found.Pnp350

#print axioms Found.Pnp350.trueL
#print axioms Found.Pnp350.Cst
#print axioms Found.Pnp350.updL_val
#print axioms Found.Pnp350.mem_trueL
#print axioms Found.Pnp350.trueL_mem
#print axioms Found.Pnp350.cst_lits
#print axioms Found.Pnp350.lits_eval
#print axioms Found.Pnp350.lits_notF
#print axioms Found.Pnp350.cst_true
#print axioms Found.Pnp350.cst_not_fals
