/-
  T330 piece 897. found/Pnp897 -- the replayed read check (route (a)-2, route R1: in the pass for
  register r, an rdx k r reads string k at the number held by r; the universal machine does the
  same read with its own rdx on the replayed stack S and compares with the logged output on O;
  this is eqO of Pnp828.stepE for a read effect, outE = strAt xs k (binV s)).

  RdChkAt: an rdx of string k with index S at o (exits eE, e0, e1) and at each exit a pop of O
  sending the matching value to ok and the others to bad. With S = s and O = encOut ov the run
  reaches ok when eqO ov (strAt xs k (binV s)) is true and bad otherwise, in two steps, with S
  unchanged, O empty and every other register kept (rdchk_run).
    * chkV, RdChkAt; chkV_chkL, rdchk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp895

namespace Found.Pnp897

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp789 (eqO)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx bsel3)
open Found.Pnp864 (encOut)
open Found.Pnp895 (pop_O)

/-- The exit: ok when the logged output matches the value v. -/
def chkV (ok bad : Nat) (ov v : Option Bool) : Nat :=
  match eqO ov v with
  | true => ok
  | false => bad

theorem chkV_chkL (ok bad : Nat) (ov : Option Bool) (s : List Bool) :
    chkV ok bad ov (Found.Pnp786.hd? s) = Found.Pnp895.chkL ok bad ov s := rfl

structure RdChkAt (q : List IIns) (o k S O eE e0 e1 ok bad : Nat) : Prop where
  rd : inthI q o = some (.rdx k S eE e0 e1)
  pE : inthI q eE = some (.base (.pop O ok bad bad))
  p0 : inthI q e0 = some (.base (.pop O bad ok bad))
  p1 : inthI q e1 = some (.base (.pop O bad bad ok))

theorem rdchk_run (xs : List (List Bool)) (q : List IIns) (o k S O eE e0 e1 ok bad : Nat)
    (h : RdChkAt q o k S O eE e0 e1 ok bad) (hSO : Nat.beq S O = false) (ov : Option Bool)
    (x : Nat -> List Bool) (hO : x O = encOut ov) :
    Exists fun y => IRuns xs q 2 o x (chkV ok bad ov (strAt xs k (binV (x S)))) y /\ y S = x S /\ y O = [] /\
      forall r, Nat.beq r O = false -> y r = x r := by
  have R1 := irun1_rdx xs q o k S eE e0 e1 h.rd x
  cases ev : strAt xs k (binV (x S)) with
  | none =>
    rw [ev] at R1
    obtain ⟨y, R2, yO, yk⟩ := pop_O xs q eE O ok bad bad h.pE ov x hO
    refine ⟨y, ?_, yk S hSO, yO, yk⟩
    have R := iruns_seq xs q 1 1 o eE _ x x y R1 R2
    cases ov with
    | none => exact R
    | some b => cases b <;> exact R
  | some v =>
    cases v with
    | false =>
      rw [ev] at R1
      obtain ⟨y, R2, yO, yk⟩ := pop_O xs q e0 O bad ok bad h.p0 ov x hO
      refine ⟨y, ?_, yk S hSO, yO, yk⟩
      have R := iruns_seq xs q 1 1 o e0 _ x x y R1 R2
      cases ov with
      | none => exact R
      | some b => cases b <;> exact R
    | true =>
      rw [ev] at R1
      obtain ⟨y, R2, yO, yk⟩ := pop_O xs q e1 O bad bad ok h.p1 ov x hO
      refine ⟨y, ?_, yk S hSO, yO, yk⟩
      have R := iruns_seq xs q 1 1 o e1 _ x x y R1 R2
      cases ov with
      | none => exact R
      | some b => cases b <;> exact R

end Found.Pnp897

#print axioms Found.Pnp897.chkV_chkL
#print axioms Found.Pnp897.rdchk_run
