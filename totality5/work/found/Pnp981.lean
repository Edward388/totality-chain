/-
  T330 piece 981. found/Pnp981 -- the glue before the range stage (route (a)-2, route R1: after the
  format stage the record position is at the end of the log and the loop counter is empty; the
  range stage starts at position 0 with T ones in its counter; a clear of the position and a copy
  of a register holding T ones into the counter do it).

  GlueAt q o i Tr K c: clears of i and K at o and o + 1, then a copy of Tr into K with scratch c
  at o + 2, exit o + 9. glue_run: with t, W, c empty, w ones in a and T ones in Tr, the block
  reaches o + 9 with RInv i t W a w 0, T ones in K and in Tr, c empty, every other register kept.
    * GlueAt; glue_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp967

namespace Found.Pnp981

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp967 (RInv)

structure GlueAt (q : List IIns) (o i Tr K c : Nat) : Prop where
  ci : ClrAt q o i (o + 1)
  ck : ClrAt q (o + 1) K (o + 2)
  du : DupAt q (o + 2) Tr K c

theorem glue_run (xs : List (List Bool)) (q : List IIns) (o i t W a Tr K c w T : Nat) (h : GlueAt q o i Tr K c)
    (hTK : Nat.beq Tr K = false) (hTc : Nat.beq Tr c = false) (hKc : Nat.beq K c = false)
    (hiT : Nat.beq i Tr = false) (hiK : Nat.beq i K = false) (hic : Nat.beq i c = false)
    (htT : Nat.beq t Tr = false) (htK : Nat.beq t K = false) (htc : Nat.beq t c = false) (hti : Nat.beq t i = false)
    (hWT : Nat.beq W Tr = false) (hWK : Nat.beq W K = false) (hWc : Nat.beq W c = false) (hWi : Nat.beq W i = false)
    (haT : Nat.beq a Tr = false) (haK : Nat.beq a K = false) (hac : Nat.beq a c = false) (hai : Nat.beq a i = false)
    (x : Nat -> List Bool) (ht : x t = []) (hW : x W = []) (ha : x a = trs w) (hT : x Tr = trs T)
    (hc : x c = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 9) y /\ RInv i t W a w 0 y /\ y K = trs T /\
      y Tr = trs T /\ y c = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r Tr = false -> Nat.beq r K = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨y0, R0, i0, k0⟩ := clr_run xs q o i (o + 1) h.ci (x i) x rfl
  obtain ⟨y1, R1, K1, k1⟩ := clr_run xs q (o + 1) K (o + 2) h.ck (y0 K) y0 rfl
  obtain ⟨y2, R2, T2, K2, c2, k2⟩ := dup_run xs q (o + 2) Tr K c h.du hTK hTc hKc T y1
    (by rw [k1 Tr hTK, k0 Tr (beq_symm i Tr hiT)]; exact hT)
    (by rw [k1 c (beq_symm K c hKc), k0 c (beq_symm i c hic)]; exact hc)
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R2
  refine ⟨_, y2, iruns_seq xs q _ _ o (o + 2) (o + 9) x y1 y2 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y0 y1 R0 R1) R2,
    ⟨?_, ?_, ?_, ?_⟩, ?_, T2, c2, fun r ri rT rK rc => ?_⟩
  · rw [k2 i hiT hiK hic, k1 i hiK, i0, Nat.zero_mul]; rfl
  · rw [k2 t htT htK htc, k1 t htK, k0 t hti]; exact ht
  · rw [k2 W hWT hWK hWc, k1 W hWK, k0 W hWi]; exact hW
  · rw [k2 a haT haK hac, k1 a haK, k0 a hai]; exact ha
  · rw [K2, K1]; exact Found.Pnp785.app_nil' _
  · rw [k2 r rT rK rc, k1 r rK, k0 r ri]

end Found.Pnp981

#print axioms Found.Pnp981.glue_run
