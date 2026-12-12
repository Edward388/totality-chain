/-
  T330 piece 895. found/Pnp895 -- the replayed pop check (route (a)-2, route R1: in the pass for
  register r, a pop of r pops the replayed stack S and compares the popped value with the logged
  output on O; this is the comparison eqO of Pnp828.stepE for a pop effect).

  PopChkAt: a pop of S at o (exits eE, e0, e1) and at each exit a pop of O sending the matching
  value to ok and the others to bad. With S = s and O = encOut ov the run reaches ok when
  eqO ov (hd? s) is true and bad otherwise, in two steps, with S = tl s, O empty and every other
  register kept (popchk_run).
    * PopChkAt, chkL; pop_O, popchk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp864
import found.Pnp789

namespace Found.Pnp895

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (hd? tl)
open Found.Pnp789 (eqO)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp831 (beq_symm)
open Found.Pnp864 (encOut)

structure PopChkAt (q : List IIns) (o S O eE e0 e1 ok bad : Nat) : Prop where
  ps : inthI q o = some (.base (.pop S eE e0 e1))
  pE : inthI q eE = some (.base (.pop O ok bad bad))
  p0 : inthI q e0 = some (.base (.pop O bad ok bad))
  p1 : inthI q e1 = some (.base (.pop O bad bad ok))

/-- The exit: ok when the logged output matches the head of the stack. -/
def chkL (ok bad : Nat) (ov : Option Bool) (s : List Bool) : Nat :=
  match eqO ov (hd? s) with
  | true => ok
  | false => bad

theorem pop_O (xs : List (List Bool)) (q : List IIns) (o O a b c : Nat) (h : inthI q o = some (.base (.pop O a b c)))
    (ov : Option Bool) (x : Nat -> List Bool) (hO : x O = encOut ov) :
    Exists fun y => IRuns xs q 1 o x (Found.Pnp855.outX a b c ov) y /\ y O = [] /\
      forall r, Nat.beq r O = false -> y r = x r :=
  Found.Pnp864.pop_out xs q o O a b c h ov x hO

theorem popchk_run (xs : List (List Bool)) (q : List IIns) (o S O eE e0 e1 ok bad : Nat) (h : PopChkAt q o S O eE e0 e1 ok bad)
    (hSO : Nat.beq S O = false) (s : List Bool) (ov : Option Bool) (x : Nat -> List Bool) (hS : x S = s)
    (hO : x O = encOut ov) :
    Exists fun y => IRuns xs q 2 o x (chkL ok bad ov s) y /\ y S = tl s /\ y O = [] /\
      forall r, Nat.beq r S = false -> Nat.beq r O = false -> y r = x r := by
  cases s with
  | nil =>
    have R1 := irun1_pop_nil xs q o S eE e0 e1 h.ps x hS
    obtain ⟨y, R2, yO, yk⟩ := pop_O xs q eE O ok bad bad h.pE ov x hO
    refine ⟨y, ?_, by rw [yk S hSO, hS]; rfl, yO, fun r _ rO => yk r rO⟩
    have R := iruns_seq xs q 1 1 o eE _ x x y R1 R2
    cases ov with
    | none => exact R
    | some b => cases b <;> exact R
  | cons b t =>
    have R1 := irun1_pop_cons xs q o S eE e0 e1 h.ps x b t hS
    have hO' : upd x S t O = encOut ov := by rw [upd_other x S O _ (beq_symm _ _ hSO)]; exact hO
    have kS : forall r, Nat.beq r S = false -> upd x S t r = x r := fun r hr => upd_other x S r _ hr
    cases b with
    | false =>
      obtain ⟨y, R2, yO, yk⟩ := pop_O xs q e0 O bad ok bad h.p0 ov (upd x S t) hO'
      refine ⟨y, ?_, by rw [yk S hSO, upd_same]; rfl, yO, fun r rS rO => by rw [yk r rO]; exact kS r rS⟩
      have R := iruns_seq xs q 1 1 o e0 _ x _ y R1 R2
      cases ov with
      | none => exact R
      | some c => cases c <;> exact R
    | true =>
      obtain ⟨y, R2, yO, yk⟩ := pop_O xs q e1 O bad bad ok h.p1 ov (upd x S t) hO'
      refine ⟨y, ?_, by rw [yk S hSO, upd_same]; rfl, yO, fun r rS rO => by rw [yk r rO]; exact kS r rS⟩
      have R := iruns_seq xs q 1 1 o e1 _ x _ y R1 R2
      cases ov with
      | none => exact R
      | some c => cases c <;> exact R

end Found.Pnp895

#print axioms Found.Pnp895.pop_O
#print axioms Found.Pnp895.popchk_run
