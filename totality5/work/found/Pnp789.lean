/-
  T330 piece 789. found/Pnp789 -- a Boolean log checker (route (a)-2, route R1: the predicate the
  universal simulator of Lemma 2.2 evaluates).

  eqO compares outcomes and chkStep checks one step of a log (pc follows, outcome as predicted
  from the replayed registers); chkLog checks the start pc and every step before T. It is true
  exactly when LogOK holds (chkLog_iff). With Pnp787, acceptance of a run of T steps is the value
  of a Boolean function of the log, so the universal simulator only has to evaluate chkLog and
  the final test, which needs one pass per register.
    * eqO, chkStep, chkAll, chkLog; eqO_iff, chkStep_iff, chkAll_iff, chkLog_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp786
import found.Pnp10

namespace Found.Pnp789

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc outOf rep LogOK)

def eqO : Option Bool -> Option Bool -> Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some a, some b => match a, b with
    | true, true => true
    | false, false => true
    | true, false => false
    | false, true => false

theorem eqO_iff : forall a b : Option Bool, eqO a b = true <-> a = b
  | none, none => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | none, some _ => Iff.intro (fun h => Bool.noConfusion h) (fun h => by cases h)
  | some _, none => Iff.intro (fun h => Bool.noConfusion h) (fun h => by cases h)
  | some true, some true => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some false, some false => Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some true, some false => Iff.intro (fun h => Bool.noConfusion h) (fun h => by cases h)
  | some false, some true => Iff.intro (fun h => Bool.noConfusion h) (fun h => by cases h)

theorem beq_iff (a b : Nat) : Nat.beq a b = true <-> a = b :=
  Iff.intro Nat.eq_of_beq_eq_true (fun h => by rw [h]; exact Found.Pnp10.beq_refl b)

theorem and_iff (a b : Bool) : (a && b) = true <-> a = true /\ b = true :=
  Iff.intro (fun h => And.intro (Found.Pnp8.and_l h) (Found.Pnp8.and_r h))
    (fun h => by rw [h.1, h.2]; rfl)

def chkStep (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (t : Nat) : Bool :=
  Nat.beq (lg (t + 1)).pc (nextPc (lg t).pc (lg t).out (inthI p (lg t).pc)) &&
    eqO (lg t).out (outOf xs (fun r => rep p c0.regs lg r t) (inthI p (lg t).pc))

theorem chkStep_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (t : Nat) :
    chkStep xs p c0 lg t = true <->
      ((lg (t + 1)).pc = nextPc (lg t).pc (lg t).out (inthI p (lg t).pc) /\
        (lg t).out = outOf xs (fun r => rep p c0.regs lg r t) (inthI p (lg t).pc)) :=
  (and_iff _ _).trans (Iff.intro (fun h => And.intro ((beq_iff _ _).1 h.1) ((eqO_iff _ _).1 h.2))
    (fun h => And.intro ((beq_iff _ _).2 h.1) ((eqO_iff _ _).2 h.2)))

/-- All steps before T. -/
def chkAll (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) : Nat -> Bool
  | 0 => true
  | T + 1 => chkAll xs p c0 lg T && chkStep xs p c0 lg T

theorem lt_succ_cases (t T : Nat) (h : t < T + 1) : t < T \/ t = T := by
  cases Nat.lt_or_ge t T with
  | inl hl => exact Or.inl hl
  | inr hg => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) hg)

theorem chkAll_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) :
    forall T, chkAll xs p c0 lg T = true <-> forall t, t < T -> chkStep xs p c0 lg t = true
  | 0 => Iff.intro (fun _ t h => absurd h (Nat.not_lt_zero t)) (fun _ => rfl)
  | T + 1 => (and_iff _ _).trans (Iff.intro
      (fun h t ht => match lt_succ_cases t T ht with
        | Or.inl hl => (chkAll_iff xs p c0 lg T).1 h.1 t hl
        | Or.inr he => by rw [he]; exact h.2)
      (fun h => And.intro ((chkAll_iff xs p c0 lg T).2 (fun t ht => h t (Nat.lt_succ_of_lt ht)))
        (h T (Nat.lt_succ_self T))))

def chkLog (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat) : Bool :=
  Nat.beq (lg 0).pc c0.pc && chkAll xs p c0 lg T

theorem chkLog_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T : Nat) :
    chkLog xs p c0 lg T = true <-> LogOK xs p c0 lg T :=
  (and_iff _ _).trans (Iff.intro
    (fun h => And.intro ((beq_iff _ _).1 h.1) (fun t ht => (chkStep_iff xs p c0 lg t).1
      ((chkAll_iff xs p c0 lg T).1 h.2 t ht)))
    (fun h => And.intro ((beq_iff _ _).2 h.1) ((chkAll_iff xs p c0 lg T).2 (fun t ht =>
      (chkStep_iff xs p c0 lg t).2 (h.2 t ht)))))

end Found.Pnp789

#print axioms Found.Pnp789.eqO_iff
#print axioms Found.Pnp789.beq_iff
#print axioms Found.Pnp789.and_iff
#print axioms Found.Pnp789.chkStep_iff
#print axioms Found.Pnp789.lt_succ_cases
#print axioms Found.Pnp789.chkAll_iff
#print axioms Found.Pnp789.chkLog_iff
