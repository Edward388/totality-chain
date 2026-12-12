/-
  T330 piece 858. found/Pnp858 -- reading one log record (route (a)-2, route R1: the pc of record s
  as unary ones on s1 and a branch on its output, ending at the start of record s + 1).

  ReadAt: the walk of Pnp856 at o (exit o + 31) and the output read of Pnp855 at o + 31. From the
  position at record s with pc p < w = p + m, W = w ones and c, t, s2, s3 empty, the run reaches
  the exit chosen by the output of record s with the position at (s + 1)(w + 2), p ones pushed on
  s1, W again w ones and c, t, s2, s3 empty; steps plus 6 ones (y i) are at most
  20 p + 15 m + 26 + 6 ones (x i) (read_run).
    * ReadAt; read_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp855
import found.Pnp856

namespace Found.Pnp858

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp834 (Dist)
open Found.Pnp855 (OutAt outX out_run)
open Found.Pnp856 (WalkOAt walkO_run)

structure ReadAt (q : List IIns) (o k c W s1 s2 s3 i t f Z O F T1 eN eF eT : Nat) : Prop where
  wk : WalkOAt q o k c W s1 s2 s3 i t f
  ot : OutAt q (o + 31) k i t Z O F T1 eN eF eT

theorem read_run (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f Z O F T1 eN eF eT : Nat)
    (h : ReadAt q o k c W s1 s2 s3 i t f Z O F T1 eN eF eT) (D : Dist c W s1 s2 s3 i t)
    (w m : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hw : w = (lg s).pc + m) (hpc : (lg s).pc < w)
    (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h2 : x s2 = []) (h3 : x s3 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 * (lg s).pc + 15 * m + 26 + 6 * ones (x i) /\
      IRuns xs q N o x (outX eN eF eT (lg s).out) y /\ binV (y i) = (s + 1) * (w + 2) /\
      y s1 = trs (lg s).pc ++ x s1 /\ y W = trs w /\ y c = [] /\ y t = [] /\ y s2 = [] /\ y s3 = [] /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, a1, W1, c1, t1, e2, e3, k1⟩ :=
    walkO_run xs q o k c W s1 s2 s3 i t f h.wk D w m lg T s hk hs hw hpc x hx hc hW ht h2 h3
  obtain ⟨N2, y, b2, R2, i2, t2, k2⟩ := out_run xs q (o + 31) k i t Z O F T1 eN eF eT h.ot D.it w lg T s hk hs y1 i1 t1
  have kk : forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = y1 r := k2
  refine ⟨N1 + N2, y, ?_, iruns_seq xs q _ _ o (o + 31) _ x y1 y R1 R2, i2, ?_, ?_, ?_, t2, ?_, ?_, ?_⟩
  · have s' := Nat.add_le_add b1 b2
    have e1 : N1 + 6 * ones (y1 i) + (N2 + 6 * ones (y i)) = N1 + N2 + 6 * ones (y i) + 6 * ones (y1 i) := by lib_nat
    have e4 : 20 * (lg s).pc + 15 * m + 5 + 6 * ones (x i) + (21 + 6 * ones (y1 i)) =
        20 * (lg s).pc + 15 * m + 26 + 6 * ones (x i) + 6 * ones (y1 i) := by lib_nat
    rw [e1, e4] at s'
    exact Found.Pnp834.le_cancel_r _ _ _ s'
  · rw [kk s1 (beq_symm i s1 D.i1) (beq_symm t s1 D.t1), a1]
  · rw [kk W D.Wi D.Wt, W1]
  · rw [kk c (beq_symm i c D.ic) (beq_symm t c D.tc), c1]
  · rw [kk s2 (beq_symm i s2 D.i2) (beq_symm t s2 D.t2), e2]
  · rw [kk s3 D.i3 D.t3, e3]
  · intro r rc rW r1 r2 r3 ri rt
    rw [kk r ri rt]
    exact k1 r rc rW r1 r2 r3 ri rt

end Found.Pnp858

#print axioms Found.Pnp858.read_run
