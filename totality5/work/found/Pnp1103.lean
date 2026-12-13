/-
  T330 piece 1103. found/Pnp1103 -- a dispatch on a small unary number (route (a)-2, route R1, the
  read replay for three strings: the string-number field of a read instruction is held in unary;
  three pops send the values 0, 1, 2 to their own exits and every larger value to a fourth exit,
  within three steps, with every other register kept).

  Disp3At: the three pops. dsel, dr: the exit and the rest of the register. disp_run: the run.
    * Disp3At, dsel, dr; disp_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1101

namespace Found.Pnp1103

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)

structure Disp3At (q : List IIns) (o r a0 a1 a2 aN : Nat) : Prop where
  p0 : Found.Pnp774.inthI q o = some (.base (.pop r a0 (o + 1) (o + 1)))
  p1 : Found.Pnp774.inthI q (o + 1) = some (.base (.pop r a1 (o + 2) (o + 2)))
  p2 : Found.Pnp774.inthI q (o + 2) = some (.base (.pop r a2 aN aN))

def dsel (a0 a1 a2 aN : Nat) : Nat -> Nat
  | 0 => a0
  | n + 1 => match n with
    | 0 => a1
    | m + 1 => match m with
      | 0 => a2
      | _ + 1 => aN

def dr : Nat -> Nat
  | 0 => 0
  | n + 1 => match n with
    | 0 => 0
    | m + 1 => match m with
      | 0 => 0
      | j + 1 => j

theorem disp_run (xs : List (List Bool)) (q : List IIns) (o r a0 a1 a2 aN : Nat) (h : Disp3At q o r a0 a1 a2 aN)
    (kf : Nat) (x : Nat -> List Bool) (hx : x r = trs kf) :
    Exists fun N => Exists fun y => N <= 3 /\ IRuns xs q N o x (dsel a0 a1 a2 aN kf) y /\ y r = trs (dr kf) /\
      forall j, Nat.beq j r = false -> y j = x j := by
  cases kf with
  | zero => exact ⟨1, x, Nat.le_succ_of_le (Nat.le_succ 1), irun1_pop_nil xs q o r a0 (o + 1) (o + 1) h.p0 x hx, hx,
      fun _ _ => rfl⟩
  | succ n =>
    have R1 := irun1_pop_cons xs q o r a0 (o + 1) (o + 1) h.p0 x true (trs n) hx
    let x1 := upd x r (trs n)
    have k1 : forall j, Nat.beq j r = false -> x1 j = x j := fun j hj => upd_other x r j _ hj
    cases n with
    | zero =>
      have R2 := irun1_pop_nil xs q (o + 1) r a1 (o + 2) (o + 2) h.p1 x1 (upd_same x r _)
      exact ⟨1 + 1, x1, Nat.le_succ 2, iruns_seq xs q 1 1 o (o + 1) a1 x x1 x1 R1 R2, upd_same x r _, k1⟩
    | succ m =>
      have R2 := irun1_pop_cons xs q (o + 1) r a1 (o + 2) (o + 2) h.p1 x1 true (trs m) (upd_same x r _)
      let x2 := upd x1 r (trs m)
      have k2 : forall j, Nat.beq j r = false -> x2 j = x j := fun j hj => (upd_other x1 r j _ hj).trans (k1 j hj)
      cases m with
      | zero =>
        have R3 := irun1_pop_nil xs q (o + 2) r a2 aN aN h.p2 x2 (upd_same x1 r _)
        exact ⟨1 + 1 + 1, x2, Nat.le_refl 3, iruns_seq xs q _ 1 o (o + 2) a2 x x2 x2
          (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3, upd_same x1 r _, k2⟩
      | succ j =>
        have R3 := irun1_pop_cons xs q (o + 2) r a2 aN aN h.p2 x2 true (trs j) (upd_same x1 r _)
        exact ⟨1 + 1 + 1, upd x2 r (trs j), Nat.le_refl 3, iruns_seq xs q _ 1 o (o + 2) aN x x2 _
          (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3, upd_same x2 r _,
          fun i hi => (upd_other x2 r i _ hi).trans (k2 i hi)⟩

end Found.Pnp1103

#print axioms Found.Pnp1103.disp_run
