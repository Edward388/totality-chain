/-
  T330 piece 870. found/Pnp870 -- reading one log record into registers (route (a)-2, route R1:
  the pc of record s as unary ones on s1 and its output on a register R, ending at the start of
  record s + 1 at a single exit).

  ReadRAt: the walk of Pnp856 at o (exit o + 31) and the stored output read of Pnp864 at o + 31
  (exit X). From the position at record s with pc p < w = p + m, W = w ones and c, t, s2, s3 empty,
  the run reaches X with the position at (s + 1)(w + 2), p ones pushed on s1, encOut of the output
  of record s pushed on R, W again w ones and c, t, s2, s3 empty; steps plus 6 ones (y i) are at
  most 20 p + 15 m + 28 + 6 ones (x i) (readR_run).
    * ReadRAt; readR_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp858
import found.Pnp864

namespace Found.Pnp870

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp856 (WalkOAt walkO_run)
open Found.Pnp864 (OutRegAt encOut outreg_run)

structure ReadRAt (q : List IIns) (o k c W s1 s2 s3 i t f Z O F T1 R eF eT X : Nat) : Prop where
  wk : WalkOAt q o k c W s1 s2 s3 i t f
  ot : OutRegAt q (o + 31) k i t Z O F T1 R eF eT X

theorem readR_run (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f Z O F T1 R eF eT X : Nat)
    (h : ReadRAt q o k c W s1 s2 s3 i t f Z O F T1 R eF eT X) (D : Dist c W s1 s2 s3 i t)
    (hRi : Nat.beq R i = false) (hRt : Nat.beq R t = false) (hRc : Nat.beq R c = false) (hRW : Nat.beq R W = false)
    (hR1 : Nat.beq R s1 = false) (hR2 : Nat.beq R s2 = false) (hR3 : Nat.beq R s3 = false)
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h2 : x s2 = []) (h3 : x s3 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 * (lg s).pc + 15 * m + 28 + 6 * ones (x i) /\
      IRuns xs q N o x X y /\ binV (y i) = (s + 1) * (w + 2) /\
      y s1 = trs (lg s).pc ++ x s1 /\ y R = encOut (lg s).out ++ x R /\ y W = trs w /\ y c = [] /\ y t = [] /\
      y s2 = [] /\ y s3 = [] /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r R = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, a1, W1, c1, t1, e2, e3, k1⟩ :=
    walkO_run xs q o k c W s1 s2 s3 i t f h.wk D w m lg T s hk hs hw hpc x hx hc hW ht h2 h3
  obtain ⟨N2, y, b2, R2, i2, t2, yR, k2⟩ :=
    outreg_run xs q (o + 31) k i t Z O F T1 R eF eT X h.ot D.it hRi hRt w lg T s hk hs y1 i1 t1
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r R = false -> y r = y1 r := k2
  have y1R : y1 R = x R := k1 R hRc hRW hR1 hR2 hR3 hRi hRt
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 31) _ x y1 y R1 R2, i2, ?_, by rw [yR, y1R], ?_, ?_, t2, ?_, ?_, ?_⟩
  · have s' := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e4 : 20 * (lg s).pc + 15 * m + 5 + 6 * ones (x i) + (23 + 6 * ones (y1 i)) =
        20 * (lg s).pc + 15 * m + 28 + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
    rw [e1, e4] at s'
    exact Found.Pnp834.le_cancel_r _ _ _ s'
  · rw [kk s1 (beq_symm i s1 D.i1) (beq_symm t s1 D.t1) (beq_symm R s1 hR1), a1]
  · rw [kk W D.Wi D.Wt (beq_symm R W hRW), W1]
  · rw [kk c (beq_symm i c D.ic) (beq_symm t c D.tc) (beq_symm R c hRc), c1]
  · rw [kk s2 (beq_symm i s2 D.i2) (beq_symm t s2 D.t2) (beq_symm R s2 hR2), e2]
  · rw [kk s3 D.i3 D.t3 (beq_symm R s3 hR3), e3]
  · intro r rc rW r1 r2 r3 ri rt rR
    rw [kk r ri rt rR]
    exact k1 r rc rW r1 r2 r3 ri rt

end Found.Pnp870

#print axioms Found.Pnp870.readR_run
