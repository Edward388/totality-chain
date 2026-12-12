/-
  T330 piece 834. found/Pnp834 -- skipping to the next record (route (a)-2, route R1: after the pc
  field of a record has been counted, the position moves to the start of the next record in time
  linear in w, with W restored later from the saved ones).

  SkipAt: the lockstep loop of Pnp832 at o (c against W), the move loop of Pnp831 at o + 5 (W into
  s3, one INC of i per one), and two INC blocks at o + 15 (Pnp804). From c = trs d, W = trs (d + m)
  and t empty, the run reaches o + 29, with binV i grown by m + 2, c and W empty, d ones saved on
  s1 and s2 and m on s3, t empty, and every register outside c, W, s1, s2, s3, i, t kept; its
  length plus 6 ones (y i) is at most 5 d + 12 m + 20 + 6 ones (x i) (skip_run).
    * SkipAt, Dist; le_cancel_r, skip_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp832
import found.Pnp819
import lib.Semi

namespace Found.Pnp834

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp831 (MvAt mv_run)
open Found.Pnp832 (LkAt lk_run)

structure SkipAt (q : List IIns) (o c W s1 s2 s3 i t f : Nat) : Prop where
  lk : LkAt q o c W s1 s2 (o + 5) f
  mv : MvAt q (o + 5) W s3 i t (o + 15)
  inc : IIncChain q (o + 15) i t 2

structure Dist (c W s1 s2 s3 i t : Nat) : Prop where
  cW : Nat.beq c W = false
  c1 : Nat.beq c s1 = false
  c2 : Nat.beq c s2 = false
  W1 : Nat.beq W s1 = false
  W2 : Nat.beq W s2 = false
  e12 : Nat.beq s1 s2 = false
  W3 : Nat.beq W s3 = false
  Wi : Nat.beq W i = false
  Wt : Nat.beq W t = false
  i3 : Nat.beq s3 i = false
  t3 : Nat.beq s3 t = false
  it : Nat.beq i t = false
  ic : Nat.beq i c = false
  i1 : Nat.beq i s1 = false
  i2 : Nat.beq i s2 = false
  tc : Nat.beq t c = false
  t1 : Nat.beq t s1 = false
  t2 : Nat.beq t s2 = false
  c3 : Nat.beq c s3 = false
  s13 : Nat.beq s1 s3 = false
  s23 : Nat.beq s2 s3 = false

theorem le_cancel_r (a b : Nat) : forall k, a + k <= b + k -> a <= b
  | 0, h => h
  | k + 1, h => le_cancel_r a b k (Nat.le_of_succ_le_succ h)

theorem skip_run (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 s3 i t f : Nat) (h : SkipAt q o c W s1 s2 s3 i t f)
    (D : Dist c W s1 s2 s3 i t) (d m : Nat) (x : Nat -> List Bool) (hc : x c = trs d) (hW : x W = trs (d + m))
    (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 5 * d + 12 * m + 20 + 6 * ones (x i) /\
      IRuns xs q N o x (o + 29) y /\ binV (y i) = binV (x i) + (m + 2) /\ y c = [] /\ y W = [] /\
      y s1 = trs d ++ x s1 /\ y s2 = trs d ++ x s2 /\ y s3 = trs m ++ x s3 /\ y t = [] /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨y1, R1, c1, W1, a1, b1, k1⟩ := lk_run xs q o c W s1 s2 (o + 5) f h.lk D.cW D.c1 D.c2 D.W1 D.W2 D.e12 m d x hc hW
  have y1t : y1 t = [] := (k1 t D.tc (Found.Pnp831.beq_symm W t D.Wt) D.t1 D.t2).trans ht
  have y1i : y1 i = x i := k1 i D.ic (Found.Pnp831.beq_symm W i D.Wi) D.i1 D.i2
  have y1s3 : y1 s3 = x s3 := k1 s3 (Found.Pnp831.beq_symm c s3 D.c3) (Found.Pnp831.beq_symm W s3 D.W3)
    (Found.Pnp831.beq_symm s1 s3 D.s13) (Found.Pnp831.beq_symm s2 s3 D.s23)
  obtain ⟨N2, y2, b2, R2, a2, i2, c2, t2, k2⟩ := mv_run xs q (o + 5) W s3 i t (o + 15) h.mv D.W3 D.Wi D.Wt D.i3 D.t3 D.it m y1 W1 y1t
  obtain ⟨N3, y3, b3, R3, i3, t3, k3⟩ := iinc_chainA xs q i t D.it 2 (o + 15) (y2 i) y2 h.inc rfl t2
  have e29 : o + 15 + 7 * 2 = o + 29 := by lib_nat
  rw [e29] at R3
  have kk : forall r, Nat.beq r W = false -> Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false ->
      y3 r = y1 r := fun r rW r3 ri rt => (k3 r ri rt).trans (k2 r rW r3 ri rt)
  refine ⟨5 * d + 1 + N2 + N3, y3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, t3, ?_⟩
  · rw [y1i] at b2
    have s : 5 * d + 1 + N2 + N3 + 6 * ones (y3 i) <= 5 * d + 1 + (12 * m + 6 * ones (x i) + 1) + 9 * 2 := by
      have := Nat.add_le_add (Nat.add_le_add_left b2 (5 * d + 1)) b3
      have e1 : 5 * d + 1 + (N2 + 6 * ones (y2 i)) + (N3 + 6 * ones (y3 i)) =
          5 * d + 1 + N2 + N3 + 6 * ones (y3 i) + 6 * ones (y2 i) := by lib_nat
      have e2 : 5 * d + 1 + (12 * m + 6 * ones (x i) + 1) + (9 * 2 + 6 * ones (y2 i)) =
          5 * d + 1 + (12 * m + 6 * ones (x i) + 1) + 9 * 2 + 6 * ones (y2 i) := by lib_nat
      rw [e1, e2] at this
      exact le_cancel_r _ _ _ this
    refine Nat.le_trans s (Nat.le_of_eq ?_)
    lib_nat
  · exact iruns_seq xs q _ _ o (o + 15) (o + 29) x y2 y3 (iruns_seq xs q _ _ o (o + 5) (o + 15) x y1 y2 R1 R2) R3
  · rw [i3, i2, y1i]; lib_nat
  · rw [kk c D.cW D.c3 (Found.Pnp831.beq_symm i c D.ic) (Found.Pnp831.beq_symm t c D.tc)]
    exact c1
  · rw [k3 W D.Wi D.Wt]; exact a2
  · rw [kk s1 (Found.Pnp831.beq_symm W s1 D.W1) D.s13 (Found.Pnp831.beq_symm i s1 D.i1) (Found.Pnp831.beq_symm t s1 D.t1)]
    exact a1
  · rw [kk s2 (Found.Pnp831.beq_symm W s2 D.W2) D.s23 (Found.Pnp831.beq_symm i s2 D.i2) (Found.Pnp831.beq_symm t s2 D.t2)]
    exact b1
  · rw [k3 s3 D.i3 D.t3, c2, y1s3]
  · intro r rc rW r1 r2 r3 ri rt
    rw [kk r rW r3 ri rt]
    exact k1 r rc rW r1 r2

end Found.Pnp834

#print axioms Found.Pnp834.le_cancel_r
#print axioms Found.Pnp834.skip_run
