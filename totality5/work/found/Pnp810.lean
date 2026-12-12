/-
  T330 piece 810. found/Pnp810 -- the count-ones loop as an indexed program fragment (route (a)-2,
  route R1: the machine form of Pnp808.cntT; with Pnp805 it reads the pc of a log record).

  CntAt q o k i c t z: at o a read of string k at the position in register i (false goes to z,
  true goes on), at o + 1 a push of true on the counter c, at o + 2 an INC block on i with spare t
  (Pnp802), at o + 9 a jump back to o. If the bits of string k at base + j, ..., base + j + d - 1
  are true and the bit at base + j + d is false, the loop ends at z within d (6 B + 6) + 1 steps,
  with i advanced by d, d trues pushed on c, t empty, and every other register kept (cnt_run).
    * CntAt, trs; trs_snoc, cnt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp804

namespace Found.Pnp810

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp779 (incL binV_inc)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)

structure CntAt (q : List IIns) (o k i c t z : Nat) : Prop where
  rd : inthI q o = some (.rdx k i o z (o + 1))
  ps : inthI q (o + 1) = some (.base (.push c true))
  inc : IIncAt q (o + 2) i t
  jb : inthI q (o + 9) = some (.base (.jmp o))

def trs : Nat -> List Bool
  | 0 => []
  | d + 1 => true :: trs d

theorem trs_snoc : forall (d : Nat) (l : List Bool), trs d ++ true :: l = trs (d + 1) ++ l
  | 0, _ => rfl
  | d + 1, l => congrArg (List.cons true) (trs_snoc d l)

theorem cnt_run (xs : List (List Bool)) (q : List IIns) (o k i c t z : Nat) (h : CntAt q o k i c t z)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hit : Nat.beq i t = false) (base B : Nat) :
    forall (d j : Nat) (x : Nat -> List Bool), binV (x i) = base + j -> x t = [] ->
      (forall e, e < d -> strAt xs k (base + j + e) = some true) -> strAt xs k (base + j + d) = some false ->
      (x i).length + d <= B ->
      Exists fun N => Exists fun y => N <= d * (6 * B + 6) + 1 /\ IRuns xs q N o x z y /\
        binV (y i) = base + j + d /\ y c = trs d ++ x c /\ y t = [] /\
        forall r, Nat.beq r i = false -> Nat.beq r c = false -> Nat.beq r t = false -> y r = x r
  | 0, j, x, hx, ht, _, hf, _ => by
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx] at r1
    rw [show base + j + 0 = base + j from rfl] at hf
    rw [hf] at r1
    exact ⟨1, x, by rw [Nat.zero_mul]; exact Nat.le_refl 1, r1, hx, rfl, ht, fun _ _ _ _ => rfl⟩
  | d + 1, j, x, hx, ht, hb, hf, hB => by
    -- read a true bit
    have r1 := irun1_rdx xs q o k i o z (o + 1) h.rd x
    rw [hx, show base + j = base + j + 0 from rfl, hb 0 (Nat.succ_pos d)] at r1
    -- push true on c
    have r2 := irun1_push xs q (o + 1) c true h.ps x
    let x2 := upd x c (true :: x c)
    have x2i : x2 i = x i := upd_other x c i _ hic
    have x2t : x2 t = [] := (upd_other x c t _ htc).trans ht
    -- INC on i
    obtain ⟨N3, y3, b3, r3, a3, t3, k3⟩ := iinc_run xs q (o + 2) i t h.inc hit (x i) x2 x2i x2t
    -- jump back
    have r4 := irun1_jmp xs q (o + 2 + 7) o h.jb y3
    -- the rest
    have hx' : binV (y3 i) = base + (j + 1) := by
      rw [a3, binV_inc, hx]; rfl
    have hb' : forall e, e < d -> strAt xs k (base + (j + 1) + e) = some true := fun e he => by
      have := hb (e + 1) (Nat.succ_lt_succ he)
      rw [show base + (j + 1) + e = base + j + (e + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 e, Nat.add_assoc (base + j) e 1]]
      exact this
    have hf' : strAt xs k (base + (j + 1) + d) = some false := by
      rw [show base + (j + 1) + d = base + j + (d + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 d, Nat.add_assoc (base + j) d 1]]
      exact hf
    have hB' : (y3 i).length + d <= B := by
      rw [a3]
      refine Nat.le_trans (Nat.add_le_add_right (len_incL (x i)) d) ?_
      rw [Nat.add_assoc, Nat.add_comm 1 d]
      exact hB
    obtain ⟨N5, y5, b5, r5, a5, c5, t5, k5⟩ := cnt_run xs q o k i c t z h hic htc hit base B d (j + 1) y3 hx' t3 hb' hf' hB'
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
    · have hl : Found.Pnp779.lead (x i) <= B :=
        Nat.le_trans (lead_le _) (Nat.le_trans (Nat.le_add_right _ (d + 1)) hB)
      have b3' : N3 <= 6 * B + 3 := Nat.le_trans b3 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 3)
      have e1 : (d + 1) * (6 * B + 6) + 1 = (6 * B + 6) + (d * (6 * B + 6) + 1) := by
        rw [Nat.succ_mul, Nat.add_comm (d * (6 * B + 6)) (6 * B + 6), Nat.add_assoc]
      rw [e1]
      refine Nat.add_le_add ?_ b5
      show 1 + 1 + N3 + 1 <= 6 * B + 3 + 3
      exact Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 2 N3)) (Nat.add_le_add_right b3' 2)) 1
    · exact iruns_seq xs q _ _ o o z x y3 y5
        (iruns_seq xs q _ _ o (o + 2 + 7) o x y3 y3
          (iruns_seq xs q _ _ o (o + 2) (o + 2 + 7) x x2 y3
            (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x x2 r1 r2) r3) r4) r5
    · rw [a5]
      rw [show base + (j + 1) + d = base + j + (d + 1) by
        rw [← Nat.add_assoc, Nat.add_right_comm (base + j) 1 d, Nat.add_assoc (base + j) d 1]]
    · rw [c5, y3c, trs_snoc]
    · intro r ri rc rt
      rw [k5 r ri rc rt, k3 r ri rt]
      exact upd_other x c r _ rc

end Found.Pnp810

#print axioms Found.Pnp810.trs_snoc
#print axioms Found.Pnp810.cnt_run
