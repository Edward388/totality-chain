/-
  T330 piece 792. found/Pnp792 -- one pass per register with one stack (route (a)-2, route R1: the
  streaming form of a register pass in the tape reduction).

  passR walks the log once, step by step, keeping only the replayed contents of register r (one
  stack, changed by one push or pop per step: Pnp786.repStep) and a flag. At a step reading r it
  compares the logged outcome with the one predicted from the stack (Pnp790.outR). Its state after
  t steps is the replay rep r at t (passR_stack), and its flag after T steps is true iff the pass
  for r succeeds (passR_iff). Each step does a constant amount of work on the stack, so the pass
  takes O(T) machine steps once the log is read in order.
    * stepOK, passR; passR_stack, passR_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp790
import found.Pnp789

namespace Found.Pnp792

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev repStep rep)
open Found.Pnp790 (regOf outR RegOK)
open Found.Pnp789 (eqO eqO_iff and_iff lt_succ_cases)

/-- The check of step t on register r from its stack. -/
def stepOK (xs : List (List Bool)) (p : List IIns) (lg : Nat -> Ev) (r t : Nat) (s : List Bool) : Bool :=
  match regOf (inthI p (lg t).pc) with
  | none => true
  | some r' => match Nat.beq r' r with
    | false => true
    | true => eqO (lg t).out (outR xs s (inthI p (lg t).pc))

/-- The pass: stack and flag after t steps. -/
def passR (xs : List (List Bool)) (p : List IIns) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (r : Nat) :
    Nat -> Prod (List Bool) Bool
  | 0 => (x0 r, true)
  | t + 1 => match passR xs p x0 lg r t with
    | (s, f) => (repStep r s (inthI p (lg t).pc), f && stepOK xs p lg r t s)

theorem passR_stack (xs : List (List Bool)) (p : List IIns) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (r : Nat) :
    forall t, (passR xs p x0 lg r t).1 = rep p x0 lg r t
  | 0 => rfl
  | t + 1 => by
    show (match passR xs p x0 lg r t with
      | (s, f) => (repStep r s (inthI p (lg t).pc), f && stepOK xs p lg r t s)).1 = _
    cases e : passR xs p x0 lg r t with
    | mk s f =>
      show repStep r s (inthI p (lg t).pc) = repStep r (rep p x0 lg r t) (inthI p (lg t).pc)
      have hs : s = rep p x0 lg r t := by
        have := passR_stack xs p x0 lg r t
        rw [e] at this
        exact this
      rw [hs]

theorem stepOK_iff (xs : List (List Bool)) (p : List IIns) (lg : Nat -> Ev) (r t : Nat) (s : List Bool) :
    stepOK xs p lg r t s = true <->
      (regOf (inthI p (lg t).pc) = some r -> (lg t).out = outR xs s (inthI p (lg t).pc)) := by
  unfold stepOK
  cases e : regOf (inthI p (lg t).pc) with
  | none => exact Iff.intro (fun _ h => by cases h) (fun _ => rfl)
  | some r' =>
    show (match Nat.beq r' r with
      | false => true
      | true => eqO (lg t).out (outR xs s (inthI p (lg t).pc))) = true <->
        (some r' = some r -> (lg t).out = outR xs s (inthI p (lg t).pc))
    cases e2 : Nat.beq r' r with
    | false =>
      refine Iff.intro (fun _ h => ?_) (fun _ => rfl)
      have er : r' = r := Option.some.inj h
      rw [er, Found.Pnp10.beq_refl] at e2
      exact Bool.noConfusion e2
    | true =>
      have er : r' = r := Nat.eq_of_beq_eq_true e2
      exact Iff.intro (fun h _ => (eqO_iff _ _).1 h) (fun h => (eqO_iff _ _).2 (h (congrArg some er)))

theorem passR_flag (xs : List (List Bool)) (p : List IIns) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (r : Nat) :
    forall T, (passR xs p x0 lg r T).2 = true <-> forall t, t < T -> stepOK xs p lg r t (rep p x0 lg r t) = true
  | 0 => Iff.intro (fun _ t h => absurd h (Nat.not_lt_zero t)) (fun _ => rfl)
  | T + 1 => by
    have hs := passR_stack xs p x0 lg r T
    show (match passR xs p x0 lg r T with
      | (s, f) => (repStep r s (inthI p (lg T).pc), f && stepOK xs p lg r T s)).2 = true <-> _
    cases e : passR xs p x0 lg r T with
    | mk s f =>
      rw [e] at hs
      have ih := passR_flag xs p x0 lg r T
      rw [e] at ih
      show (f && stepOK xs p lg r T s) = true <-> _
      rw [show s = rep p x0 lg r T from hs]
      exact (and_iff _ _).trans (Iff.intro
        (fun h t ht => match lt_succ_cases t T ht with
          | Or.inl hl => ih.1 h.1 t hl
          | Or.inr he => by rw [he]; exact h.2)
        (fun h => And.intro (ih.2 (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h T (Nat.lt_succ_self T))))

/-- The pass succeeds iff the check for register r holds. -/
theorem passR_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T r : Nat) :
    (passR xs p c0.regs lg r T).2 = true <-> RegOK xs p c0 lg T r :=
  (passR_flag xs p c0.regs lg r T).trans (Iff.intro
    (fun h t ht => (stepOK_iff xs p lg r t _).1 (h t ht))
    (fun h t ht => (stepOK_iff xs p lg r t _).2 (h t ht)))

end Found.Pnp792

#print axioms Found.Pnp792.passR_stack
#print axioms Found.Pnp792.stepOK_iff
#print axioms Found.Pnp792.passR_flag
#print axioms Found.Pnp792.passR_iff
