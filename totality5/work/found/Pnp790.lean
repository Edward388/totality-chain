/-
  T330 piece 790. found/Pnp790 -- the log check split by register (route (a)-2, route R1: the k
  passes of Santhanam's tape reduction).

  regOf ins is the register an instruction's outcome depends on (popped register, index register;
  none for push and jump). The outcome predicted for a step depends only on the replay of that
  register (outOf_one). So the log check is the pc check together with one check per register:
  for register r, every step whose instruction reads r has the outcome predicted from the replay of
  r alone (log_split). A checker makes one pass for the pcs and one pass per register; each pass
  replays a single register.
    * regOf, outR, PcOK, RegOK; outOf_one, log_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp786

namespace Found.Pnp790

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (binV strAt IIns inthI)
open Found.Pnp786 (Ev hd? nextPc outOf rep LogOK)

def regOf : Option IIns -> Option Nat
  | some (.base (.pop r _ _ _)) => some r
  | some (.rdx _ i _ _ _) => some i
  | none => none
  | some (.base (.push _ _)) => none
  | some (.base (.jmp _)) => none

/-- The outcome predicted from the contents s of the register the instruction reads. -/
def outR (xs : List (List Bool)) (s : List Bool) : Option IIns -> Option Bool
  | some (.base (.pop _ _ _ _)) => hd? s
  | some (.rdx k _ _ _ _) => strAt xs k (binV s)
  | none => none
  | some (.base (.push _ _)) => none
  | some (.base (.jmp _)) => none

theorem outOf_one (xs : List (List Bool)) (f : Nat -> List Bool) : forall ins : Option IIns,
    outOf xs f ins = match regOf ins with
      | none => none
      | some r => outR xs (f r) ins
  | some (.base (.pop _ _ _ _)) => rfl
  | some (.rdx _ _ _ _ _) => rfl
  | none => rfl
  | some (.base (.push _ _)) => rfl
  | some (.base (.jmp _)) => rfl

def PcOK (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat) : Prop :=
  (lg 0).pc = c0.pc /\ (forall t, t < T -> (lg (t + 1)).pc = nextPc (lg t).pc (lg t).out (inthI p (lg t).pc)) /\
    (forall t, t < T -> regOf (inthI p (lg t).pc) = none -> (lg t).out = none)

/-- The pass for register r. -/
def RegOK (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T r : Nat) : Prop :=
  forall t, t < T -> regOf (inthI p (lg t).pc) = some r ->
    (lg t).out = outR xs (rep p c0.regs lg r t) (inthI p (lg t).pc)

theorem log_split (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat) :
    LogOK xs p c0 lg T <-> PcOK p c0 lg T /\ forall r, RegOK xs p c0 lg T r := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · refine And.intro (And.intro h.1 (And.intro (fun t ht => (h.2 t ht).1) (fun t ht hn => ?_))) (fun r t ht hr => ?_)
    · rw [(h.2 t ht).2, outOf_one, hn]
    · rw [(h.2 t ht).2, outOf_one, hr]
  · refine And.intro h.1.1 (fun t ht => And.intro (h.1.2.1 t ht) ?_)
    rw [outOf_one]
    cases e : regOf (inthI p (lg t).pc) with
    | none => exact h.1.2.2 t ht e
    | some r => exact h.2 r t ht e

end Found.Pnp790

#print axioms Found.Pnp790.outOf_one
#print axioms Found.Pnp790.log_split
