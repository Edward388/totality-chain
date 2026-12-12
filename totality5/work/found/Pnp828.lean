/-
  T330 piece 828. found/Pnp828 -- the effect-based register pass with one stack (route (a)-2,
  route R1: Pnp792 on guessed effects, so a pass reads only the records).

  passE walks the records once, keeping the replayed contents of register r (changed by the
  guessed effect, Pnp825.effStep) and a flag; at a step whose effect is decided by r it compares
  the logged outcome with the one predicted from the stack (Pnp825.outE). Its stack after t steps
  is repE (passE_stack), and its flag after T steps is true iff the check RegOKE of Pnp826 holds
  (passE_iff). No instruction is fetched.
    * stepE, passE; passE_stack, stepE_iff, passE_flag, passE_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp826
import found.Pnp789

namespace Found.Pnp828

open Found.Pnp20 (Cfg)
open Found.Pnp786 (Ev)
open Found.Pnp789 (eqO eqO_iff and_iff lt_succ_cases)
open Found.Pnp825 (Eff effStep repE regE outE)
open Found.Pnp826 (RegOKE)

/-- The check of step t on register r from its stack. -/
def stepE (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t : Nat) (s : List Bool) : Bool :=
  match regE (ef t) with
  | none => true
  | some r' => match Nat.beq r' r with
    | false => true
    | true => eqO (lg t).out (outE xs s (ef t))

/-- The pass: stack and flag after t steps. -/
def passE (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff) (r : Nat) :
    Nat -> Prod (List Bool) Bool
  | 0 => (x0 r, true)
  | t + 1 => match passE xs x0 lg ef r t with
    | (s, f) => (effStep r s (ef t), f && stepE xs lg ef r t s)

theorem passE_stack (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff) (r : Nat) :
    forall t, (passE xs x0 lg ef r t).1 = repE x0 ef r t
  | 0 => rfl
  | t + 1 => by
    show (match passE xs x0 lg ef r t with
      | (s, f) => (effStep r s (ef t), f && stepE xs lg ef r t s)).1 = _
    cases e : passE xs x0 lg ef r t with
    | mk s f =>
      show effStep r s (ef t) = effStep r (repE x0 ef r t) (ef t)
      have hs : s = repE x0 ef r t := by
        have := passE_stack xs x0 lg ef r t
        rw [e] at this
        exact this
      rw [hs]

theorem stepE_iff (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t : Nat) (s : List Bool) :
    stepE xs lg ef r t s = true <->
      (regE (ef t) = some r -> (lg t).out = outE xs s (ef t)) := by
  unfold stepE
  cases e : regE (ef t) with
  | none => exact Iff.intro (fun _ h => by cases h) (fun _ => rfl)
  | some r' =>
    show (match Nat.beq r' r with
      | false => true
      | true => eqO (lg t).out (outE xs s (ef t))) = true <->
        (some r' = some r -> (lg t).out = outE xs s (ef t))
    cases e2 : Nat.beq r' r with
    | false =>
      refine Iff.intro (fun _ h => ?_) (fun _ => rfl)
      have er : r' = r := Option.some.inj h
      rw [er, Found.Pnp10.beq_refl] at e2
      exact Bool.noConfusion e2
    | true =>
      have er : r' = r := Nat.eq_of_beq_eq_true e2
      exact Iff.intro (fun h _ => (eqO_iff _ _).1 h) (fun h => (eqO_iff _ _).2 (h (congrArg some er)))

theorem passE_flag (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff) (r : Nat) :
    forall T, (passE xs x0 lg ef r T).2 = true <-> forall t, t < T -> stepE xs lg ef r t (repE x0 ef r t) = true
  | 0 => Iff.intro (fun _ t h => absurd h (Nat.not_lt_zero t)) (fun _ => rfl)
  | T + 1 => by
    have hs := passE_stack xs x0 lg ef r T
    show (match passE xs x0 lg ef r T with
      | (s, f) => (effStep r s (ef T), f && stepE xs lg ef r T s)).2 = true <-> _
    cases e : passE xs x0 lg ef r T with
    | mk s f =>
      rw [e] at hs
      have ih := passE_flag xs x0 lg ef r T
      rw [e] at ih
      show (f && stepE xs lg ef r T s) = true <-> _
      rw [show s = repE x0 ef r T from hs]
      exact (and_iff _ _).trans (Iff.intro
        (fun h t ht => match lt_succ_cases t T ht with
          | Or.inl hl => ih.1 h.1 t hl
          | Or.inr he => by rw [he]; exact h.2)
        (fun h => And.intro (ih.2 (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h T (Nat.lt_succ_self T))))

/-- The pass succeeds iff the effect-based check for register r holds. -/
theorem passE_iff (xs : List (List Bool)) (c0 : Cfg) (lg : Nat -> Ev) (ef : Nat -> Eff) (T r : Nat) :
    (passE xs c0.regs lg ef r T).2 = true <-> RegOKE xs c0 lg ef T r :=
  (passE_flag xs c0.regs lg ef r T).trans (Iff.intro
    (fun h t ht => (stepE_iff xs lg ef r t _).1 (h t ht))
    (fun h t ht => (stepE_iff xs lg ef r t _).2 (h t ht)))

end Found.Pnp828

#print axioms Found.Pnp828.passE_stack
#print axioms Found.Pnp828.stepE_iff
#print axioms Found.Pnp828.passE_flag
#print axioms Found.Pnp828.passE_iff
