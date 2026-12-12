/-
  T330 piece 856. found/Pnp856 -- walking to the output field of a record (route (a)-2, route R1:
  the pc of the record is counted on the way, and the walk stops at the two output bits read by
  Pnp855).

  WalkOAt: the count-ones loop at o (exit o + 10), the lockstep loop of Pnp832 at o + 10 (c
  against W, exit o + 15), the move loop of Pnp831 at o + 15 (W into s3 with one INC per one,
  exit o + 25), and transfers of s3 and s2 back onto W at o + 25 and o + 28 (exit o + 31). From the
  position at the record s (s (w + 2)), with pc p < w = p + m, W = w ones and c, t, s2, s3 empty,
  the run reaches o + 31 with the position at s (w + 2) + w, p ones pushed on s1, W again w ones
  and c, t, s2, s3 empty; steps plus 6 ones (y i) are at most 20 p + 15 m + 5 + 6 ones (x i)
  (walkO_run).
    * WalkOAt; walkO_cost, walkO_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp837

namespace Found.Pnp856

open Found.Pnp774 (IIns binV strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (CntAt trs)
open Found.Pnp808 (ltB_true ltB_self)
open Found.Pnp811 (strAt_log_pc)
open Found.Pnp819 (ones)
open Found.Pnp820 (cnt_runA)
open Found.Pnp831 (beq_symm MvAt mv_run)
open Found.Pnp832 (LkAt lk_run)
open Found.Pnp834 (Dist)
open Found.Pnp835 (TrAt tr_run trs_app)

structure WalkOAt (q : List IIns) (o k c W s1 s2 s3 i t f : Nat) : Prop where
  cnt : CntAt q o k i c t (o + 10)
  lk : LkAt q (o + 10) c W s1 s2 (o + 15) f
  mv : MvAt q (o + 15) W s3 i t (o + 25)
  t3 : TrAt q (o + 25) s3 W (o + 28)
  t2 : TrAt q (o + 28) s2 W (o + 31)

theorem walkO_cost (N1 N2 p m a b c : Nat) (h1 : N1 + b <= 12 * p + a + 1) (h2 : N2 + c <= 12 * m + b + 1) :
    N1 + (5 * p + 1) + N2 + (3 * m + 1) + (3 * p + 1) + c <= 20 * p + 15 * m + 5 + a := by
  have s := Nat.add_le_add h1 h2
  have e1 : N1 + b + (N2 + c) = N1 + N2 + c + b := by lib_nat
  have e2 : 12 * p + a + 1 + (12 * m + b + 1) = 12 * p + 12 * m + 2 + a + b := by lib_nat
  rw [e1, e2] at s
  have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) (8 * p + 3 * m + 3)
  have e3 : N1 + N2 + c + (8 * p + 3 * m + 3) = N1 + (5 * p + 1) + N2 + (3 * m + 1) + (3 * p + 1) + c := by lib_nat
  have e4 : 12 * p + 12 * m + 2 + a + (8 * p + 3 * m + 3) = 20 * p + 15 * m + 5 + a := by lib_nat
  rw [e3, e4] at s'
  exact s'

theorem walkO_run (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f : Nat)
    (h : WalkOAt q o k c W s1 s2 s3 i t f) (D : Dist c W s1 s2 s3 i t)
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h2 : x s2 = []) (h3 : x s3 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 * (lg s).pc + 15 * m + 5 + 6 * ones (x i) /\
      IRuns xs q N o x (o + 31) y /\ binV (y i) = s * (w + 2) + w /\ y s1 = trs (lg s).pc ++ x s1 /\
      y W = trs w /\ y c = [] /\ y t = [] /\ y s2 = [] /\ y s3 = [] /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  have hb : forall e, e < (lg s).pc -> strAt xs k (s * (w + 2) + 0 + e) = some true := fun e he => by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s e hk hs (Nat.lt_trans he hpc), ltB_true e _ he]
  have hf : strAt xs k (s * (w + 2) + 0 + (lg s).pc) = some false := by
    rw [Nat.add_zero, strAt_log_pc xs k w lg T s _ hk hs hpc, ltB_self]
  obtain ⟨N1, y1, b1, R1, i1, c1, t1, k1⟩ :=
    cnt_runA xs q o k i c t (o + 10) h.cnt D.ic D.tc D.it (s * (w + 2)) (lg s).pc 0 x hx ht hb hf
  have y1W : y1 W = trs ((lg s).pc + m) := by
    rw [k1 W D.Wi (beq_symm c W D.cW) D.Wt, hW, hw]
  have y1c : y1 c = trs (lg s).pc := by rw [c1, hc, Found.Pnp785.app_nil']
  obtain ⟨y2, R2, c2, W2, a2, a2', k2⟩ :=
    lk_run xs q (o + 10) c W s1 s2 (o + 15) f h.lk D.cW D.c1 D.c2 D.W1 D.W2 D.e12 m (lg s).pc y1 y1c y1W
  have y2t : y2 t = [] := by
    rw [k2 t D.tc (beq_symm W t D.Wt) D.t1 D.t2]; exact t1
  obtain ⟨N3, y3, b3, R3, a3, i3, c3, t3, k3⟩ := mv_run xs q (o + 15) W s3 i t (o + 25) h.mv D.W3 D.Wi D.Wt D.i3 D.t3 D.it m y2 W2 y2t
  have y2i : y2 i = y1 i := k2 i D.ic (beq_symm W i D.Wi) D.i1 D.i2
  obtain ⟨z1, R4, z1a, z1b, zk1⟩ := tr_run xs q (o + 25) s3 W (o + 28) h.t3 (beq_symm W s3 D.W3) m y3
    (by rw [c3, k2 s3 (beq_symm c s3 D.c3) (beq_symm W s3 D.W3) (beq_symm s1 s3 D.s13) (beq_symm s2 s3 D.s23),
      k1 s3 D.i3 (beq_symm c s3 D.c3) D.t3, h3, Found.Pnp785.app_nil'])
  have z1s2 : z1 s2 = trs (lg s).pc := by
    rw [zk1 s2 D.s23 (beq_symm W s2 D.W2), k3 s2 (beq_symm W s2 D.W2) D.s23 (beq_symm i s2 D.i2) (beq_symm t s2 D.t2), a2',
      k1 s2 (beq_symm i s2 D.i2) (beq_symm c s2 D.c2) (beq_symm t s2 D.t2), h2, Found.Pnp785.app_nil']
  obtain ⟨y, R5, ya, yb, yk⟩ := tr_run xs q (o + 28) s2 W (o + 31) h.t2 (beq_symm W s2 D.W2) (lg s).pc z1 z1s2
  have kz : forall r, Nat.beq r s3 = false -> Nat.beq r W = false -> Nat.beq r s2 = false -> y r = y3 r :=
    fun r r3 rW r2 => (yk r r2 rW).trans (zk1 r r3 rW)
  have yi : y i = y3 i := kz i (beq_symm s3 i D.i3) (beq_symm W i D.Wi) D.i2
  refine ⟨N1 + (5 * (lg s).pc + 1) + N3 + (3 * m + 1) + (3 * (lg s).pc + 1), y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ya, ?_, ?_⟩
  · rw [yi]
    rw [y2i] at b3
    exact walkO_cost N1 N3 (lg s).pc m (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y3 i)) b1 b3
  · exact iruns_seq xs q _ _ o (o + 28) (o + 31) x z1 y
      (iruns_seq xs q _ _ o (o + 25) (o + 28) x y3 z1
        (iruns_seq xs q _ _ o (o + 15) (o + 25) x y2 y3
          (iruns_seq xs q _ _ o (o + 10) (o + 15) x y1 y2 R1 R2) R3) R4) R5
  · rw [yi, i3, y2i, i1, Nat.add_zero, hw, Nat.add_assoc]
  · rw [kz s1 D.s13 (beq_symm W s1 D.W1) D.e12, k3 s1 (beq_symm W s1 D.W1) D.s13 (beq_symm i s1 D.i1) (beq_symm t s1 D.t1), a2,
      k1 s1 (beq_symm i s1 D.i1) (beq_symm c s1 D.c1) (beq_symm t s1 D.t1)]
  · rw [yb, z1b, a3, Found.Pnp785.app_nil', trs_app, hw]
  · rw [kz c D.c3 D.cW D.c2, k3 c D.cW D.c3 (beq_symm i c D.ic) (beq_symm t c D.tc), c2]
  · rw [kz t (beq_symm s3 t D.t3) (beq_symm W t D.Wt) D.t2, t3]
  · rw [yk s3 (beq_symm s2 s3 D.s23) (beq_symm W s3 D.W3), z1a]
  · intro r rc rW r1 r2 r3 ri rt
    rw [kz r r3 rW r2, k3 r rW r3 ri rt, k2 r rc rW r1 r2]
    exact k1 r ri rc rt

end Found.Pnp856

#print axioms Found.Pnp856.walkO_cost
#print axioms Found.Pnp856.walkO_run
