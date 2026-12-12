/-
  T330 piece 832. found/Pnp832 -- popping two unary registers in lockstep (route (a)-2, route R1:
  with c = pc ones and W = w ones, popping both until c is empty leaves w - pc ones on W without
  any subtraction, and saves both counts).

  LkAt q o c W s1 s2 e f: at o a pop of c (empty goes to e), at o + 1 a push of true on s1, at
  o + 2 a pop of W (empty goes to f), at o + 3 a push of true on s2, at o + 4 a jump back to o.
  From c = trs d and W = trs (d + m) the loop ends at e within 5 d + 1 steps with c empty,
  W = trs m, d trues pushed on s1 and on s2, and the other registers kept (lk_run).
    * LkAt; lk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp831

namespace Found.Pnp832

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs trs_snoc)
open Found.Pnp831 (beq_symm)

structure LkAt (q : List IIns) (o c W s1 s2 e f : Nat) : Prop where
  p0 : inthI q o = some (.base (.pop c e (o + 1) (o + 1)))
  p1 : inthI q (o + 1) = some (.base (.push s1 true))
  p2 : inthI q (o + 2) = some (.base (.pop W f (o + 3) (o + 3)))
  p3 : inthI q (o + 3) = some (.base (.push s2 true))
  p4 : inthI q (o + 4) = some (.base (.jmp o))

theorem trs_add : forall d m : Nat, trs (d + 1 + m) = true :: trs (d + m)
  | _, 0 => rfl
  | d, m + 1 => congrArg (List.cons true) (trs_add d m)

theorem lk_run (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 e f : Nat) (h : LkAt q o c W s1 s2 e f)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false) (m : Nat) :
    forall (d : Nat) (x : Nat -> List Bool), x c = trs d -> x W = trs (d + m) ->
      Exists fun y => IRuns xs q (5 * d + 1) o x e y /\ y c = [] /\ y W = trs m /\
        y s1 = trs d ++ x s1 /\ y s2 = trs d ++ x s2 /\
        forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r
  | 0, x, hc, hW => ⟨x, irun1_pop_nil xs q o c e (o + 1) (o + 1) h.p0 x hc, hc,
      by rw [hW, Nat.zero_add], rfl, rfl, fun _ _ _ _ _ => rfl⟩
  | d + 1, x, hc, hW => by
    have r0 := irun1_pop_cons xs q o c e (o + 1) (o + 1) h.p0 x true (trs d) hc
    let x1 := upd x c (trs d)
    have r1 := irun1_push xs q (o + 1) s1 true h.p1 x1
    let x2 := upd x1 s1 (true :: x1 s1)
    have x2W : x2 W = true :: trs (d + m) := by
      show upd x1 s1 (true :: x1 s1) W = _
      rw [upd_other x1 s1 W _ hW1]
      show upd x c (trs d) W = _
      rw [upd_other x c W _ (beq_symm c W hcW), hW, trs_add]
    have r2 := irun1_pop_cons xs q (o + 2) W f (o + 3) (o + 3) h.p2 x2 true (trs (d + m)) x2W
    let x3 := upd x2 W (trs (d + m))
    have r3 := irun1_push xs q (o + 3) s2 true h.p3 x3
    let x4 := upd x3 s2 (true :: x3 s2)
    have r4 := irun1_jmp xs q (o + 3 + 1) o h.p4 x4
    have x4c : x4 c = trs d := by
      show upd x3 s2 (true :: x3 s2) c = trs d
      rw [upd_other x3 s2 c _ hc2]
      show upd x2 W (trs (d + m)) c = trs d
      rw [upd_other x2 W c _ hcW]
      show upd x1 s1 (true :: x1 s1) c = trs d
      rw [upd_other x1 s1 c _ hc1]
      exact upd_same x c _
    have x4W : x4 W = trs (d + m) := by
      show upd x3 s2 (true :: x3 s2) W = _
      rw [upd_other x3 s2 W _ hW2]
      exact upd_same x2 W _
    obtain ⟨y, R, yc, yW, y1, y2, yk⟩ := lk_run xs q o c W s1 s2 e f h hcW hc1 hc2 hW1 hW2 h12 m d x4 x4c x4W
    have x4s1 : x4 s1 = true :: x s1 := by
      show upd x3 s2 (true :: x3 s2) s1 = _
      rw [upd_other x3 s2 s1 _ h12]
      show upd x2 W (trs (d + m)) s1 = _
      rw [upd_other x2 W s1 _ (beq_symm W s1 hW1)]
      show upd x1 s1 (true :: x1 s1) s1 = _
      rw [upd_same]
      show true :: upd x c (trs d) s1 = _
      rw [upd_other x c s1 _ (beq_symm c s1 hc1)]
    have x4s2 : x4 s2 = true :: x s2 := by
      show upd x3 s2 (true :: x3 s2) s2 = _
      rw [upd_same]
      show true :: upd x2 W (trs (d + m)) s2 = _
      rw [upd_other x2 W s2 _ (beq_symm W s2 hW2)]
      show true :: upd x1 s1 (true :: x1 s1) s2 = _
      rw [upd_other x1 s1 s2 _ (beq_symm s1 s2 h12)]
      show true :: upd x c (trs d) s2 = _
      rw [upd_other x c s2 _ (beq_symm c s2 hc2)]
    have e5 : 5 * (d + 1) + 1 = 1 + 1 + 1 + 1 + 1 + (5 * d + 1) := by
      rw [Nat.mul_succ, Nat.add_comm (5 * d) 5, Nat.add_assoc]
    refine ⟨y, ?_, yc, yW, ?_, ?_, ?_⟩
    · rw [e5]
      exact iruns_seq xs q _ _ o o e x x4 y
        (iruns_seq xs q _ _ o (o + 3 + 1) o x x4 x4
          (iruns_seq xs q _ _ o (o + 3) (o + 3 + 1) x x3 x4
            (iruns_seq xs q _ _ o (o + 2) (o + 3) x x2 x3
              (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 r0 r1) r2) r3) r4) R
    · rw [y1, x4s1, trs_snoc]
    · rw [y2, x4s2, trs_snoc]
    · intro r rc rW r1' r2'
      rw [yk r rc rW r1' r2']
      show upd x3 s2 (true :: x3 s2) r = x r
      rw [upd_other x3 s2 r _ r2']
      show upd x2 W (trs (d + m)) r = x r
      rw [upd_other x2 W r _ rW]
      show upd x1 s1 (true :: x1 s1) r = x r
      rw [upd_other x1 s1 r _ r1']
      exact upd_other x c r _ rc

end Found.Pnp832

#print axioms Found.Pnp832.trs_add
#print axioms Found.Pnp832.lk_run
