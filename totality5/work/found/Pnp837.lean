/-
  T330 piece 837. found/Pnp837 -- walking one log record (route (a)-2, route R1: read the pc of the
  record at the position register and move to the start of the next record, in time linear in w).

  WalkAt: the count-ones loop of Pnp810 at o (exit o + 10), the skip of Pnp834 at o + 10 (exit
  o + 39), and two transfers of Pnp835 at o + 39 and o + 42 (s3 then s2 back onto W, exit o + 45).
  If string k is the log string encLog w lg T, the position register holds s (w + 2) with s < T,
  the pc p of record s is below w = p + m, W holds w ones and c, t, s2, s3 are empty, the run
  reaches o + 45 with the position at (s + 1)(w + 2), p ones pushed on s1, W again w ones, c, t,
  s2, s3 empty and every other register kept; steps plus 6 ones (y i) are at most
  20 p + 15 m + 23 + 6 ones (x i) (walk_run).
    * WalkAt; pos_next, walk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp834
import found.Pnp835
import found.Pnp811
import found.Pnp820
import found.Pnp785

namespace Found.Pnp837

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
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (SkipAt Dist skip_run)
open Found.Pnp835 (TrAt tr_run trs_app)

structure WalkAt (q : List IIns) (o k c W s1 s2 s3 i t f : Nat) : Prop where
  cnt : CntAt q o k i c t (o + 10)
  sk : SkipAt q (o + 10) c W s1 s2 s3 i t f
  t3 : TrAt q (o + 39) s3 W (o + 42)
  t2 : TrAt q (o + 42) s2 W (o + 45)

theorem pos_next (s p m : Nat) : s * (p + m + 2) + p + (m + 2) = (s + 1) * (p + m + 2) := by lib_nat

theorem cost_sum (N1 N2 p m a b c : Nat) (h1 : N1 + b <= 12 * p + a + 1) (h2 : N2 + c <= 5 * p + 12 * m + 20 + b) :
    N1 + N2 + (3 * m + 1) + (3 * p + 1) + c <= 20 * p + 15 * m + 23 + a := by
  have h := Nat.add_le_add h1 h2
  have e1 : N1 + b + (N2 + c) = N1 + N2 + c + b := by lib_nat
  have e2 : 12 * p + a + 1 + (5 * p + 12 * m + 20 + b) = 17 * p + 12 * m + 21 + a + b := by lib_nat
  rw [e1, e2] at h
  have h' := Found.Pnp834.le_cancel_r _ _ b h
  have e3 : N1 + N2 + (3 * m + 1) + (3 * p + 1) + c = N1 + N2 + c + (3 * p + 3 * m + 2) := by lib_nat
  have e4 : 20 * p + 15 * m + 23 + a = 17 * p + 12 * m + 21 + a + (3 * p + 3 * m + 2) := by lib_nat
  rw [e3, e4]
  exact Nat.add_le_add_right h' _

theorem walk_run (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f : Nat)
    (h : WalkAt q o k c W s1 s2 s3 i t f) (D : Dist c W s1 s2 s3 i t)
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h2 : x s2 = []) (h3 : x s3 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 * (lg s).pc + 15 * m + 23 + 6 * ones (x i) /\
      IRuns xs q N o x (o + 45) y /\ binV (y i) = (s + 1) * (w + 2) /\ y s1 = trs (lg s).pc ++ x s1 /\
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
  obtain ⟨N2, y2, b2, R2, i2, c2, W2, a2, a2', a3, t2, k2⟩ :=
    skip_run xs q (o + 10) c W s1 s2 s3 i t f h.sk D (lg s).pc m y1 y1c y1W t1
  have e39 : o + 10 + 29 = o + 39 := rfl
  rw [e39] at R2
  obtain ⟨z1, R3, z1a, z1b, zk1⟩ := tr_run xs q (o + 39) s3 W (o + 42) h.t3 (beq_symm W s3 D.W3) m y2
    (by rw [a3, k1 s3 D.i3 (beq_symm c s3 D.c3) D.t3, h3, Found.Pnp785.app_nil'])
  have z1s2 : z1 s2 = trs (lg s).pc := by
    rw [zk1 s2 (Found.Pnp834.Dist.s23 D) (beq_symm W s2 D.W2), a2',
      k1 s2 (beq_symm i s2 D.i2) (beq_symm c s2 D.c2) (beq_symm t s2 D.t2), h2, Found.Pnp785.app_nil']
  obtain ⟨y, R4, ya, yb, yk⟩ := tr_run xs q (o + 42) s2 W (o + 45) h.t2 (beq_symm W s2 D.W2) (lg s).pc z1 z1s2
  have kz : forall r, Nat.beq r s3 = false -> Nat.beq r W = false -> Nat.beq r s2 = false -> y r = y2 r :=
    fun r r3 rW r2 => (yk r r2 rW).trans (zk1 r r3 rW)
  have yi : y i = y2 i := kz i (beq_symm s3 i D.i3) (beq_symm W i D.Wi) D.i2
  refine ⟨N1 + N2 + (3 * m + 1) + (3 * (lg s).pc + 1), y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ya, ?_, ?_⟩
  · rw [yi]
    exact cost_sum N1 N2 (lg s).pc m (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y2 i)) b1 b2
  · exact iruns_seq xs q _ _ o (o + 42) (o + 45) x z1 y
      (iruns_seq xs q _ _ o (o + 39) (o + 42) x y2 z1
        (iruns_seq xs q _ _ o (o + 10) (o + 39) x y1 y2 R1 R2) R3) R4
  · rw [yi, i2, i1, Nat.add_zero, hw]
    exact pos_next s (lg s).pc m
  · rw [kz s1 D.s13 (beq_symm W s1 D.W1) D.e12, a2, k1 s1 (beq_symm i s1 D.i1) (beq_symm c s1 D.c1) (beq_symm t s1 D.t1)]
  · rw [yb, z1b, W2, Found.Pnp785.app_nil', trs_app, hw]
  · rw [kz c D.c3 D.cW D.c2, c2]
  · rw [kz t (beq_symm s3 t D.t3) (beq_symm W t D.Wt) D.t2, t2]
  · rw [yk s3 (beq_symm s2 s3 D.s23) (beq_symm W s3 D.W3), z1a]
  · intro r rc rW r1 r2 r3 ri rt
    rw [kz r r3 rW r2, k2 r rc rW r1 r2 r3 ri rt]
    exact k1 r ri rc rt

end Found.Pnp837

#print axioms Found.Pnp837.pos_next
#print axioms Found.Pnp837.cost_sum
#print axioms Found.Pnp837.walk_run
