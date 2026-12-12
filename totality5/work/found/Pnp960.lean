/-
  T330 piece 960. found/Pnp960 -- the acceptance test of the universal check (route (a)-2, route
  R1: count the pc field of a record of the log into a register (Pnp811) and compare it with the
  accepting place H of the simulated program (Pnp958); the test reaches Acc exactly when the record
  has pc H, and Bad otherwise).

  AccChkAt q o k i c t H Acc Bad: the counting loop at o with exit o + 10, and the comparison of c
  with H at o + 10. From the start of record s (s < T, pc below w) with c and t empty, the test
  reaches Acc when (lg s).pc = H (acc_yes) and Bad when (lg s).pc differs from H (acc_no).
    * AccChkAt; acc_cnt, acc_yes, acc_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp811
import found.Pnp958
import found.Pnp785

namespace Found.Pnp960

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (CntAt trs)
open Found.Pnp811 (cnt_record)
open Found.Pnp958 (CmpAt cmp_eq cmp_ne)

structure AccChkAt (q : List IIns) (o k i c t H Acc Bad : Nat) : Prop where
  cn : CntAt q o k i c t (o + 10)
  cm : CmpAt q (o + 10) c H Acc Bad

theorem acc_cnt (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = []) (hc : x c = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 10) y /\ y c = trs (lg s).pc := by
  obtain ⟨N, y, _, R, _, yc, _⟩ := cnt_record xs q o k i c t (o + 10) h.cn hic htc hit w lg T s hk hs hpc
    ((x i).length + (lg s).pc) x hx ht (Nat.le_refl _)
  refine ⟨N, y, R, ?_⟩
  rw [yc, hc]; exact Found.Pnp785.app_nil' _

theorem acc_yes (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = []) (hc : x c = [])
    (hH : (lg s).pc = H) :
    Exists fun N => Exists fun y => IRuns xs q N o x Acc y := by
  obtain ⟨N1, y1, R1, y1c⟩ := acc_cnt xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x hx ht hc
  rw [hH] at y1c
  obtain ⟨N2, y2, R2⟩ := cmp_eq xs q c Acc Bad H (o + 10) y1 h.cm y1c
  exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o (o + 10) Acc x y1 y2 R1 R2⟩

theorem acc_no (xs : List (List Bool)) (q : List IIns) (o k i c t H Acc Bad : Nat) (h : AccChkAt q o k i c t H Acc Bad)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false)
    (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T)) (hs : s < T)
    (hpc : (lg s).pc < w) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2)) (ht : x t = []) (hc : x c = [])
    (hH : (lg s).pc = H -> False) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  obtain ⟨N1, y1, R1, y1c⟩ := acc_cnt xs q o k i c t H Acc Bad h hic htc hit w lg T s hk hs hpc x hx ht hc
  obtain ⟨N2, y2, R2⟩ := cmp_ne xs q c Acc Bad H (o + 10) (lg s).pc y1 h.cm y1c hH
  exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o (o + 10) Bad x y1 y2 R1 R2⟩

end Found.Pnp960

#print axioms Found.Pnp960.acc_cnt
#print axioms Found.Pnp960.acc_yes
#print axioms Found.Pnp960.acc_no
