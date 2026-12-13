/-
  T330 piece 1324. found/Pnp1324 -- loading one segment of a window (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, part (c5): SegAt q o c1 c2 s d e is SkipCAt at o (counter c1) followed
  by DecNAt at o + 3 (counter c2). seg_run: from k ones in c1, n ones in c2, encC l in s and ld in d it
  ends at e with d = rA (decL n (dropC k l)) ld (the n cells after the first k pushed on d), both
  counters empty and s = encC (dropC n (dropC k l)), within 3 k + 5 n + 2 steps, keeping the other
  registers. Two such runs give a window register (Pnp1322 win_reg)).

  SegAt, Dist4; seg_run.
    * SegAt; seg_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1323

namespace Found.Pnp1324

open Found.Pnp20 (Cfg upd)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC decL SkipCAt DecNAt skipC_run decN_run)

structure SegAt (q : List IIns) (o c1 c2 s d e : Nat) : Prop where
  sk : SkipCAt q o c1 s (o + 3)
  dc : DecNAt q (o + 3) c2 s d e

/-- The four registers of a segment load are distinct. -/
structure Dist4 (c1 c2 s d : Nat) : Prop where
  c12 : Nat.beq c1 c2 = false
  c1s : Nat.beq c1 s = false
  c1d : Nat.beq c1 d = false
  c2s : Nat.beq c2 s = false
  c2d : Nat.beq c2 d = false
  sd : Nat.beq s d = false

theorem seg_run (xs : List (List Bool)) (q : List IIns) (o c1 c2 s d e : Nat) (he : SegAt q o c1 c2 s d e)
    (hd : Dist4 c1 c2 s d) (k n : Nat) (l : List (Option Bool)) (ld : List Bool) (x : Nat -> List Bool)
    (h1 : x c1 = onesL k) (h2 : x c2 = onesL n) (hs : x s = encC l) (hdd : x d = ld) :
    Exists fun N => Exists fun y => N <= 3 * k + 5 * n + 2 /\ IRuns xs q N o x e y /\
      y c1 = [] /\ y c2 = [] /\ y s = encC (dropC n (dropC k l)) /\ y d = rA (decL n (dropC k l)) ld /\
      forall i, Nat.beq i c1 = false -> Nat.beq i c2 = false -> Nat.beq i s = false -> Nat.beq i d = false ->
        y i = x i := by
  obtain ⟨N1, y1, b1, R1, y1c, y1s, y1k⟩ := skipC_run xs q o c1 s (o + 3) he.sk hd.c1s k l x h1 hs
  have c2' : y1 c2 = onesL n := by rw [y1k c2 (hcd' c2 c1 hd.c12) hd.c2s]; exact h2
  have d' : y1 d = ld := by rw [y1k d (hcd' d c1 hd.c1d) (hcd' d s hd.sd)]; exact hdd
  obtain ⟨N2, y2, b2, R2, y2c, y2s, y2d, y2k⟩ := decN_run xs q (o + 3) c2 s d e he.dc hd.c2s hd.c2d hd.sd n
    (dropC k l) ld y1 c2' y1s d'
  refine ⟨N1 + N2, y2, ?_, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, y2c, y2s, y2d, ?_⟩
  · have e : 3 * k + 5 * n + 2 = (3 * k + 1) + (5 * n + 1) := by lib_nat
    rw [e]; exact Nat.add_le_add b1 b2
  · rw [y2k c1 hd.c12 hd.c1s hd.c1d]; exact y1c
  · intro i i1 i2 i3 i4; rw [y2k i i2 i3 i4]; exact y1k i i1 i3

end Found.Pnp1324

#print axioms Found.Pnp1324.seg_run
