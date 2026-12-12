/-
  T330 piece 1002. found/Pnp1002 -- outcomes at steps that read no register do not matter (route
  (a)-2, route R1, toward the soundness of the universal check: the check of Pnp1000 leaves the
  outcome field of a record free at a step whose instruction reads no register, while the run
  lemma run_iff_passes (Pnp829) asks it to be none there; setting it to none changes neither the
  next pc nor any register pass).

  fixO P lg: the log with the outcome set to none where the instruction at the pc reads no
  register. nextPc_irr: at an instruction that reads no register the next pc does not depend on
  the outcome. stepE_congr, passE_congr: a register pass depends on the outcomes only at steps
  whose effect reads a register. passE_fix: the passes of lg and fixO P lg agree for the effects
  efP P lg. fix_pc, fix_out: the fields of fixO.
    * fixOut, fixO; nextPc_irr, stepE_congr, passE_congr, passE_fix, fix_pc, fix_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1000

namespace Found.Pnp1002

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp790 (regOf)
open Found.Pnp825 (Eff effOf regE regE_effOf effStep)
open Found.Pnp828 (stepE passE)
open Found.Pnp1000 (efP)

def fixOut (o : Option Bool) : Option Nat -> Option Bool
  | none => none
  | some _ => o

def fixO (P : List IIns) (lg : Nat -> Ev) (t : Nat) : Ev :=
  Ev.mk (lg t).pc (fixOut (lg t).out (regOf (inthI P (lg t).pc)))

theorem fix_pc (P : List IIns) (lg : Nat -> Ev) (t : Nat) : (fixO P lg t).pc = (lg t).pc := rfl

theorem fix_out (P : List IIns) (lg : Nat -> Ev) (t : Nat) (h : regOf (inthI P (lg t).pc) = none) :
    (fixO P lg t).out = none := by
  show fixOut (lg t).out (regOf (inthI P (lg t).pc)) = none
  rw [h]
  rfl

theorem nextPc_irr (pc : Nat) (o o' : Option Bool) : forall ins : Option IIns, regOf ins = none ->
    nextPc pc o ins = nextPc pc o' ins
  | none, _ => rfl
  | some (.base (.push _ _)), _ => rfl
  | some (.base (.jmp _)), _ => rfl
  | some (.base (.pop _ _ _ _)), h => by cases h
  | some (.rdx _ _ _ _ _), h => by cases h

theorem stepE_congr (xs : List (List Bool)) (lg lg' : Nat -> Ev) (ef : Nat -> Eff) (r t : Nat) (s : List Bool)
    (h : regE (ef t) = none \/ (lg t).out = (lg' t).out) : stepE xs lg ef r t s = stepE xs lg' ef r t s := by
  unfold stepE
  cases e : regE (ef t) with
  | none => rfl
  | some r' =>
    cases h with
    | inl h0 => rw [e] at h0; cases h0
    | inr ho => rw [ho]

theorem passE_congr (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg lg' : Nat -> Ev) (ef : Nat -> Eff) (r : Nat) :
    forall T, (forall t, t < T -> regE (ef t) = none \/ (lg t).out = (lg' t).out) ->
      passE xs x0 lg ef r T = passE xs x0 lg' ef r T
  | 0, _ => rfl
  | T + 1, h => by
    show (match passE xs x0 lg ef r T with
      | (s, f) => (effStep r s (ef T), f && stepE xs lg ef r T s)) =
      (match passE xs x0 lg' ef r T with
      | (s, f) => (effStep r s (ef T), f && stepE xs lg' ef r T s))
    rw [passE_congr xs x0 lg lg' ef r T (fun t ht => h t (Nat.lt_succ_of_lt ht))]
    cases passE xs x0 lg' ef r T with
    | mk s f =>
      show (effStep r s (ef T), f && stepE xs lg ef r T s) = (effStep r s (ef T), f && stepE xs lg' ef r T s)
      rw [stepE_congr xs lg lg' ef r T s (h T (Nat.lt_succ_self T))]

theorem passE_fix (xs : List (List Bool)) (x0 : Nat -> List Bool) (P : List IIns) (lg : Nat -> Ev) (r T : Nat) :
    passE xs x0 lg (efP P lg) r T = passE xs x0 (fixO P lg) (efP P lg) r T :=
  passE_congr xs x0 lg (fixO P lg) (efP P lg) r T (fun t _ => by
    cases e : regOf (inthI P (lg t).pc) with
    | none =>
      refine Or.inl ?_
      show regE (effOf (inthI P (lg t).pc)) = none
      rw [regE_effOf, e]
    | some i =>
      refine Or.inr ?_
      show (lg t).out = fixOut (lg t).out (regOf (inthI P (lg t).pc))
      rw [e]
      rfl)

end Found.Pnp1002

#print axioms Found.Pnp1002.fix_pc
#print axioms Found.Pnp1002.fix_out
#print axioms Found.Pnp1002.nextPc_irr
#print axioms Found.Pnp1002.stepE_congr
#print axioms Found.Pnp1002.passE_congr
#print axioms Found.Pnp1002.passE_fix
