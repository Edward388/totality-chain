/-
  T330 piece 786. found/Pnp786 -- a run log checked register by register (route (a)-2, route R1:
  the logic of Santhanam's tape reduction, Lemma 2.1, on the indexed model).

  A log gives for every step its pc and its outcome (the popped bit or the bit read, none for an
  empty pop or a read past the end, none for push and jump). rep r lg t replays, from the start
  registers, only the events of the log that touch register r. LogOK: the log starts at the start
  pc, every pc follows from the previous pc and outcome, and every outcome is the one predicted
  from the replayed registers (the head of the replayed popped register, the string bit at the
  replayed index). Then the log is the run: at every step up to T the pc is the logged pc and
  every register is its replay (log_run). A checker therefore needs one pass per register over
  the log, and never the whole configuration.
    * Ev, hd?, tl, nextPc, outOf, repStep, rep, LogOK; outOf_congr, step_ok, log_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp774

namespace Found.Pnp786

open Found.Pnp20 (Ins Cfg exec popTo upd selR)
open Found.Pnp774 (binV strAt IIns inthI iexec istep irun)

structure Ev where
  pc : Nat
  out : Option Bool

def hd? : List Bool -> Option Bool
  | [] => none
  | b :: _ => some b

def tl : List Bool -> List Bool
  | [] => []
  | _ :: t => t

/-- The pc after an instruction with a given outcome. -/
def nextPc (pc : Nat) (o : Option Bool) : Option IIns -> Nat
  | none => pc
  | some (.base (.push _ _)) => pc + 1
  | some (.base (.pop _ e z w)) => match o with
    | none => e
    | some false => z
    | some true => w
  | some (.base (.jmp l)) => l
  | some (.rdx _ _ e z w) => match o with
    | none => e
    | some false => z
    | some true => w

/-- The outcome predicted from the registers. -/
def outOf (xs : List (List Bool)) (regs : Nat -> List Bool) : Option IIns -> Option Bool
  | some (.base (.pop r _ _ _)) => hd? (regs r)
  | some (.rdx k i _ _ _) => strAt xs k (binV (regs i))
  | none => none
  | some (.base (.push _ _)) => none
  | some (.base (.jmp _)) => none

/-- The effect of one event on register r. -/
def repStep (r : Nat) (s : List Bool) : Option IIns -> List Bool
  | some (.base (.push r' b)) => selR (Nat.beq r r') (b :: s) s
  | some (.base (.pop r' _ _ _)) => selR (Nat.beq r r') (tl s) s
  | none => s
  | some (.base (.jmp _)) => s
  | some (.rdx _ _ _ _ _) => s

/-- Register r replayed along the log. -/
def rep (p : List IIns) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (r : Nat) : Nat -> List Bool
  | 0 => x0 r
  | t + 1 => repStep r (rep p x0 lg r t) (inthI p (lg t).pc)

def LogOK (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat) : Prop :=
  (lg 0).pc = c0.pc /\ forall t, t < T ->
    (lg (t + 1)).pc = nextPc (lg t).pc (lg t).out (inthI p (lg t).pc) /\
    (lg t).out = outOf xs (fun r => rep p c0.regs lg r t) (inthI p (lg t).pc)

theorem outOf_congr (xs : List (List Bool)) (f g : Nat -> List Bool) (h : forall r, f r = g r) :
    forall ins : Option IIns, outOf xs f ins = outOf xs g ins
  | some (.base (.pop r _ _ _)) => congrArg hd? (h r)
  | some (.rdx k i _ _ _) => congrArg (fun l => strAt xs k (binV l)) (h i)
  | none => rfl
  | some (.base (.push _ _)) => rfl
  | some (.base (.jmp _)) => rfl

/-- One step of the machine agrees with the logged event. -/
theorem step_ok (xs : List (List Bool)) (p : List IIns) (c : Cfg) (o : Option Bool)
    (ho : o = outOf xs c.regs (inthI p c.pc)) :
    (istep xs p c).pc = nextPc c.pc o (inthI p c.pc) /\
      forall r, (istep xs p c).regs r = repStep r (c.regs r) (inthI p c.pc) := by
  show (iexec xs c (inthI p c.pc)).pc = _ /\ forall r, (iexec xs c (inthI p c.pc)).regs r = _
  rw [ho]
  cases inthI p c.pc with
  | none => exact And.intro rfl (fun _ => rfl)
  | some ins =>
    cases ins with
    | rdx k i e z w =>
      show (match strAt xs k (binV (c.regs i)) with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk w c.regs).pc = (match strAt xs k (binV (c.regs i)) with
        | none => e
        | some false => z
        | some true => w) /\ forall r, (match strAt xs k (binV (c.regs i)) with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk w c.regs).regs r = c.regs r
      cases strAt xs k (binV (c.regs i)) with
      | none => exact And.intro rfl (fun _ => rfl)
      | some b => cases b with
        | false => exact And.intro rfl (fun _ => rfl)
        | true => exact And.intro rfl (fun _ => rfl)
    | base ins =>
      cases ins with
      | push r' b =>
        refine And.intro rfl (fun r => ?_)
        show selR (Nat.beq r r') (b :: c.regs r') (c.regs r) = selR (Nat.beq r r') (b :: c.regs r) (c.regs r)
        cases e1 : Nat.beq r r' with
        | false => rfl
        | true =>
          have er : r = r' := Nat.eq_of_beq_eq_true e1
          rw [er]
      | jmp l => exact And.intro rfl (fun _ => rfl)
      | pop r' e z w =>
        show (popTo c r' e z w (c.regs r')).pc = (match hd? (c.regs r') with
          | none => e
          | some false => z
          | some true => w) /\ forall r, (popTo c r' e z w (c.regs r')).regs r =
            selR (Nat.beq r r') (tl (c.regs r)) (c.regs r)
        cases h : c.regs r' with
        | nil =>
          refine And.intro rfl (fun r => ?_)
          show c.regs r = selR (Nat.beq r r') (tl (c.regs r)) (c.regs r)
          cases e1 : Nat.beq r r' with
          | false => rfl
          | true =>
            have er : r = r' := Nat.eq_of_beq_eq_true e1
            rw [er, h]
            rfl
        | cons b t =>
          cases b with
          | false =>
            refine And.intro rfl (fun r => ?_)
            show selR (Nat.beq r r') t (c.regs r) = selR (Nat.beq r r') (tl (c.regs r)) (c.regs r)
            cases e1 : Nat.beq r r' with
            | false => rfl
            | true =>
              have er : r = r' := Nat.eq_of_beq_eq_true e1
              rw [er, h]
              rfl
          | true =>
            refine And.intro rfl (fun r => ?_)
            show selR (Nat.beq r r') t (c.regs r) = selR (Nat.beq r r') (tl (c.regs r)) (c.regs r)
            cases e1 : Nat.beq r r' with
            | false => rfl
            | true =>
              have er : r = r' := Nat.eq_of_beq_eq_true e1
              rw [er, h]
              rfl

/-- A checked log is the run. -/
theorem log_run (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat)
    (hok : LogOK xs p c0 lg T) : forall t, t <= T ->
      (irun xs p t c0).pc = (lg t).pc /\ forall r, (irun xs p t c0).regs r = rep p c0.regs lg r t
  | 0, _ => And.intro hok.1.symm (fun _ => rfl)
  | t + 1, h => by
    have ih := log_run xs p c0 lg T hok t (Nat.le_of_succ_le h)
    have ht := hok.2 t h
    have run_s : irun xs p (t + 1) c0 = istep xs p (irun xs p t c0) := runS t c0
    rw [run_s]
    have ho : (lg t).out = outOf xs (irun xs p t c0).regs (inthI p (irun xs p t c0).pc) := by
      rw [ht.2, ih.1]
      exact outOf_congr xs _ _ (fun r => (ih.2 r).symm) _
    have so := step_ok xs p (irun xs p t c0) (lg t).out ho
    refine And.intro ?_ (fun r => ?_)
    · rw [so.1, ht.1, ih.1]
    · rw [so.2 r, ih.2 r, ih.1]
      rfl
where
  runS : forall (t : Nat) (c : Cfg), irun xs p (t + 1) c = istep xs p (irun xs p t c)
    | 0, _ => rfl
    | t + 1, c => runS t (istep xs p c)

end Found.Pnp786

#print axioms Found.Pnp786.outOf_congr
#print axioms Found.Pnp786.step_ok
#print axioms Found.Pnp786.log_run
