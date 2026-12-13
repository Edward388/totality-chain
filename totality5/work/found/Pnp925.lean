/-
  T330 piece 925. found/Pnp925 -- the exit of the replay is the pass check (route (a)-2, route R1:
  the exit resX of Pnp922 is ok exactly when the check stepE of Pnp828 passes for the effect of the
  instruction, and bad otherwise; for a read of string kf the universal machine reads its string dsel ku0 ku1 ku2 kuN kf, which
  holds the simulated string kf).

  If lg t has output ov, ef t = effOf (some ins) and, for a read of string kf, string dsel ku0 ku1 ku2 kuN kf of xs agrees
  with string kf of the simulated strings xsim, then resX ... ins is ok when stepE xsim lg ef d0 t s
  is true (res_ok) and bad when it is false (res_bad).
    * RdAgree; stepE_pop, stepE_rd, res_val, res_ok, res_bad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp922

namespace Found.Pnp925

open Found.Pnp1103 (dsel)
open Found.Pnp774 (IIns binV strAt)
open Found.Pnp786 (Ev hd?)
open Found.Pnp789 (eqO)
open Found.Pnp825 (Eff effOf)
open Found.Pnp828 (stepE)
open Found.Pnp895 (chkL)
open Found.Pnp897 (chkV)
open Found.Pnp922 (resX)

/-- For a read of string kf, string dsel ku0 ku1 ku2 kuN kf of xs is string kf of xsim. -/
def RdAgree (xs xsim : List (List Bool)) (ku0 ku1 ku2 kuN : Nat) : IIns -> Prop
  | .rdx kf _ _ _ _ => forall j, strAt xs (dsel ku0 ku1 ku2 kuN kf) j = strAt xsim kf j
  | .base _ => True

theorem stepE_pop (xsim : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (d0 t e : Nat) (s : List Bool)
    (h : ef t = .pop e) : stepE xsim lg ef d0 t s =
      (match Nat.beq e d0 with
        | false => true
        | true => eqO (lg t).out (hd? s)) := by
  unfold stepE; rw [h]; rfl

theorem stepE_rd (xsim : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (d0 t kf e : Nat) (s : List Bool)
    (h : ef t = .rd kf e) : stepE xsim lg ef d0 t s =
      (match Nat.beq e d0 with
        | false => true
        | true => eqO (lg t).out (strAt xsim kf (binV s))) := by
  unfold stepE; rw [h]; rfl

theorem res_val (xs xsim : List (List Bool)) (ku0 ku1 ku2 kuN ok bad : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (d0 t : Nat)
    (s : List Bool) (ins : IIns) (he : ef t = effOf (some ins)) (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins) :
    resX xs ku0 ku1 ku2 kuN ok bad (lg t).out s d0 ins =
      (match stepE xsim lg ef d0 t s with
        | true => ok
        | false => bad) := by
  cases ins with
  | base bb =>
    cases bb with
    | push r b =>
      have : stepE xsim lg ef d0 t s = true := by unfold stepE; rw [he]; rfl
      rw [this]; rfl
    | pop e a1 a2 a3 =>
      rw [stepE_pop xsim lg ef d0 t e s he]
      show (match Nat.beq e d0 with
        | true => chkL ok bad (lg t).out s
        | false => ok) = _
      cases Nat.beq e d0 with
      | false => rfl
      | true =>
        show (match eqO (lg t).out (hd? s) with
          | true => ok
          | false => bad) = _
        cases eqO (lg t).out (hd? s) <;> rfl
    | jmp l =>
      have : stepE xsim lg ef d0 t s = true := by unfold stepE; rw [he]; rfl
      rw [this]; rfl
  | rdx kf e a2 a3 a4 =>
    rw [stepE_rd xsim lg ef d0 t kf e s he]
    show (match Nat.beq e d0 with
      | true => chkV ok bad (lg t).out (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s))
      | false => ok) = _
    have hs : strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s) = strAt xsim kf (binV s) := ha (binV s)
    cases Nat.beq e d0 with
    | false => rfl
    | true =>
      show (match eqO (lg t).out (strAt xs (dsel ku0 ku1 ku2 kuN kf) (binV s)) with
        | true => ok
        | false => bad) = _
      rw [hs]

theorem res_ok (xs xsim : List (List Bool)) (ku0 ku1 ku2 kuN ok bad : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (d0 t : Nat)
    (s : List Bool) (ins : IIns) (he : ef t = effOf (some ins)) (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins)
    (hc : stepE xsim lg ef d0 t s = true) : resX xs ku0 ku1 ku2 kuN ok bad (lg t).out s d0 ins = ok := by
  rw [res_val xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 t s ins he ha, hc]

theorem res_bad (xs xsim : List (List Bool)) (ku0 ku1 ku2 kuN ok bad : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (d0 t : Nat)
    (s : List Bool) (ins : IIns) (he : ef t = effOf (some ins)) (ha : RdAgree xs xsim ku0 ku1 ku2 kuN ins)
    (hc : stepE xsim lg ef d0 t s = false) : resX xs ku0 ku1 ku2 kuN ok bad (lg t).out s d0 ins = bad := by
  rw [res_val xs xsim ku0 ku1 ku2 kuN ok bad lg ef d0 t s ins he ha, hc]

end Found.Pnp925

#print axioms Found.Pnp925.stepE_pop
#print axioms Found.Pnp925.stepE_rd
#print axioms Found.Pnp925.res_val
#print axioms Found.Pnp925.res_ok
#print axioms Found.Pnp925.res_bad
