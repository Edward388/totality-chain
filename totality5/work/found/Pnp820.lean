/-
  T330 piece 820. found/Pnp820 -- amortized cost of the count-ones loop (route (a)-2, route R1:
  reading a pc field of length d costs O(d + ones) steps, so a pass over T records costs O(T w)).

  Same loop as Pnp810 (CntAt); with the potential 6 ones of the position register the run ends
  at z within 12 d + 6 ones (x i) + 1 steps less 6 ones of the final position (cnt_runA).
    * cnt_runA (with the identities ar_a, ar_b).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp810
import found.Pnp819
import lib.Semi

namespace Found.Pnp820

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp779 (incL binV_inc lead)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp810 (CntAt trs trs_snoc)
open Found.Pnp819 (ones ones_inc)

theorem ar_a (N3 N5 Y : Nat) : 1 + 1 + N3 + 1 + N5 + Y = (N3 + 3) + (N5 + Y) := by lib_nat

theorem ar_b (L B D O : Nat) (h : B + L = O + 6) : (L + 3 + 3) + (12 * D + B + 1) = 12 * (D + 1) + O + 1 := by
  have e : (L + 3 + 3) + (12 * D + B + 1) = 12 * D + (B + L) + 7 := by lib_nat
  rw [e, h]
  lib_nat

theorem cnt_runA (xs : List (List Bool)) (q : List IIns) (o k i c t z : Nat) (h : CntAt q o k i c t z)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false) (base : Nat) :
    forall (d j : Nat) (x : Nat -> List Bool), binV (x i) = base + j -> x t = [] ->
      (forall e, e < d -> strAt xs k (base + j + e) = some true) -> strAt xs k (base + j + d) = some false ->
      Exists fun N => Exists fun y => N + 6 * ones (y i) <= 12 * d + 6 * ones (x i) + 1 /\ IRuns xs q N o x z y /\
        binV (y i) = base + j + d /\ y c = trs d ++ x c /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r
  | 0, j, x, hx, ht, _, hf => by
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx] at r1
    rw [show base + j + 0 = base + j from rfl] at hf
    rw [hf] at r1
    refine ⟨1, x, ?_, r1, hx, rfl, ht, fun _ _ _ _ => rfl⟩
    have e : 1 + 6 * ones (x i) = 12 * 0 + 6 * ones (x i) + 1 := by lib_nat
    rw [e]
    exact Nat.le_refl _
  | d + 1, j, x, hx, ht, hb, hf => by
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx, show base + j = base + j + 0 from rfl, hb 0 (Nat.succ_pos d)] at r1
    have r2 := irun1_push xs q (o + 1) c true h.ps x
    let x2 := upd x c (true :: x c)
    have x2i : x2 i = x i := upd_other x c i _ hic
    have x2t : x2 t = [] := (upd_other x c t _ htc).trans ht
    obtain ⟨N3, y3, b3, r3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc hit (x i) x2 x2i x2t
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.jb y3
    have hx' : binV (y3 i) = base + (j + 1) := by
      rw [a3, binV_inc, hx]; rfl
    have hb' : forall e, e < d -> strAt xs k (base + (j + 1) + e) = some true := fun e he => by
      have := hb (e + 1) (Nat.succ_lt_succ he)
      rw [show base + (j + 1) + e = base + j + (e + 1) by lib_nat]
      exact this
    have hf' : strAt xs k (base + (j + 1) + d) = some false := by
      rw [show base + (j + 1) + d = base + j + (d + 1) by lib_nat]
      exact hf
    obtain ⟨N5, y5, b5, r5, a5, c5, t5, k5⟩ := cnt_runA xs q o k i c t z h hic htc hit base d (j + 1) y3 hx' t3 hb' hf'
    have y3c : y3 c = true :: x c := by
      have hci : Nat.beq c i = false := by
        cases e : Nat.beq c i with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true e] at hic; rw [Found.Pnp10.beq_refl] at hic; cases hic
      have hct : Nat.beq c t = false := by
        cases e : Nat.beq c t with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true e] at htc; rw [Found.Pnp10.beq_refl] at htc; cases htc
      rw [k3 c hci hct]
      exact upd_same x c _
    refine ⟨1 + 1 + N3 + 1 + N5, y5, ?_, ?_, ?_, ?_, t5, ?_⟩
    · rw [ar_a]
      have e1 : 6 * ones (incL (x i)) + 6 * lead (x i) = 6 * ones (x i) + 6 := by
        rw [← Nat.mul_add, ones_inc, Nat.mul_add]
      rw [a3] at b5
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right b3 3) b5) (Nat.le_of_eq ?_)
      exact ar_b _ _ d _ e1
    · exact iruns_seq xs q _ _ o o z x y3 y5
        (iruns_seq xs q _ _ o (o + 2 + 7) o x y3 y3
          (iruns_seq xs q _ _ o (o + 2) (o + 2 + 7) x x2 y3
            (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x2 r1 r2) r3) r4) r5
    · rw [a5]
      lib_nat
    · rw [c5, y3c, trs_snoc]
    · intro r ri rc rt
      rw [k5 r ri rc rt, k3 r ri rt]
      exact upd_other x c r _ rc

end Found.Pnp820

#print axioms Found.Pnp820.ar_a
#print axioms Found.Pnp820.ar_b
#print axioms Found.Pnp820.cnt_runA
