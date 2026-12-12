/-
  T330 piece 939. found/Pnp939 -- walking a record of any string (route (a)-2, route R1: the walk
  of Pnp856 reads only the leading ones of the pc field and the bit after them; so it runs on any
  string whose record has p ones and then a zero at its start, not only on encLog strings. The
  universal verifier must also handle certificate strings that are not logs).

  walkO_runG: from the position bs with p ones at bs, ..., bs + p - 1 and a zero at bs + p in string
  k, w = p + m, W = w ones and c, t, s2, s3 empty, the walk reaches o + 31 with the position at
  bs + w, p ones pushed on s1, W again w ones, c, t, s2, s3 empty and the other registers kept.
    * walkO_runG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp856

namespace Found.Pnp939

open Found.Pnp774 (IIns binV strAt)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp819 (ones)
open Found.Pnp820 (cnt_runA)
open Found.Pnp831 (beq_symm mv_run)
open Found.Pnp832 (lk_run)
open Found.Pnp834 (Dist)
open Found.Pnp835 (tr_run trs_app)
open Found.Pnp856 (WalkOAt walkO_cost)

theorem walkO_runG (xs : List (List Bool)) (q : List IIns) (o k c W s1 s2 s3 i t f : Nat)
    (h : WalkOAt q o k c W s1 s2 s3 i t f) (D : Dist c W s1 s2 s3 i t)
    (w p m bs : Nat) (hw : w = p + m)
    (hb : forall e, e < p -> strAt xs k (bs + 0 + e) = some true) (hf : strAt xs k (bs + 0 + p) = some false)
    (x : Nat -> List Bool) (hx : binV (x i) = bs) (hc : x c = []) (hW : x W = trs w) (ht : x t = [])
    (h2 : x s2 = []) (h3 : x s3 = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 20 * p + 15 * m + 5 + 6 * ones (x i) /\
      IRuns xs q N o x (o + 31) y /\ binV (y i) = bs + w /\ y s1 = trs p ++ x s1 /\
      y W = trs w /\ y c = [] /\ y t = [] /\ y s2 = [] /\ y s3 = [] /\
      forall r, Nat.beq r c = false -> Nat.beq r W = false -> Nat.beq r s1 = false -> Nat.beq r s2 = false ->
        Nat.beq r s3 = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, c1, t1, k1⟩ :=
    cnt_runA xs q o k i c t (o + 10) h.cnt D.ic D.tc D.it bs p 0 x hx ht hb hf
  have y1W : y1 W = trs (p + m) := by
    rw [k1 W D.Wi (beq_symm c W D.cW) D.Wt, hW, hw]
  have y1c : y1 c = trs p := by rw [c1, hc, Found.Pnp785.app_nil']
  obtain ⟨y2, R2, c2, W2, a2, a2', k2⟩ :=
    lk_run xs q (o + 10) c W s1 s2 (o + 15) f h.lk D.cW D.c1 D.c2 D.W1 D.W2 D.e12 m p y1 y1c y1W
  have y2t : y2 t = [] := by
    rw [k2 t D.tc (beq_symm W t D.Wt) D.t1 D.t2]; exact t1
  obtain ⟨N3, y3, b3, R3, a3, i3, c3, t3, k3⟩ := mv_run xs q (o + 15) W s3 i t (o + 25) h.mv D.W3 D.Wi D.Wt D.i3 D.t3 D.it m y2 W2 y2t
  have y2i : y2 i = y1 i := k2 i D.ic (beq_symm W i D.Wi) D.i1 D.i2
  obtain ⟨z1, R4, z1a, z1b, zk1⟩ := tr_run xs q (o + 25) s3 W (o + 28) h.t3 (beq_symm W s3 D.W3) m y3
    (by rw [c3, k2 s3 (beq_symm c s3 D.c3) (beq_symm W s3 D.W3) (beq_symm s1 s3 D.s13) (beq_symm s2 s3 D.s23),
      k1 s3 D.i3 (beq_symm c s3 D.c3) D.t3, h3, Found.Pnp785.app_nil'])
  have z1s2 : z1 s2 = trs p := by
    rw [zk1 s2 D.s23 (beq_symm W s2 D.W2), k3 s2 (beq_symm W s2 D.W2) D.s23 (beq_symm i s2 D.i2) (beq_symm t s2 D.t2), a2',
      k1 s2 (beq_symm i s2 D.i2) (beq_symm c s2 D.c2) (beq_symm t s2 D.t2), h2, Found.Pnp785.app_nil']
  obtain ⟨y, R5, ya, yb, yk⟩ := tr_run xs q (o + 28) s2 W (o + 31) h.t2 (beq_symm W s2 D.W2) p z1 z1s2
  have kz : forall r, Nat.beq r s3 = false -> Nat.beq r W = false -> Nat.beq r s2 = false -> y r = y3 r :=
    fun r r3 rW r2 => (yk r r2 rW).trans (zk1 r r3 rW)
  have yi : y i = y3 i := kz i (beq_symm s3 i D.i3) (beq_symm W i D.Wi) D.i2
  refine ⟨N1 + (5 * p + 1) + N3 + (3 * m + 1) + (3 * p + 1), y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ya, ?_, ?_⟩
  · rw [yi]
    rw [y2i] at b3
    exact walkO_cost N1 N3 p m (6 * ones (x i)) (6 * ones (y1 i)) (6 * ones (y3 i)) b1 b3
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

end Found.Pnp939

#print axioms Found.Pnp939.walkO_runG
