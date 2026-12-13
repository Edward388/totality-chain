/-
  T330 piece 1112. found/Pnp1112 -- the output block of the universal checker (route (a)-2, the
  end of the diagonal simulator, PNP_MAP notes 85 and 88: the check leaves at Bad when the log is
  not a valid run or is a valid accepting run, and at o3 when it is a valid rejecting run; the
  output register 16 is cleared and holds true after Bad and nothing after o3, then the program
  jumps to its end E. From Bad the block takes |x 16| + 3 steps, from o3 |x 16| + 2, and every
  register other than 16 is kept).

  OutAt: the two exits. out_acc, out_rej.
    * OutAt; out_acc, out_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp861
import found.Pnp1101

namespace Found.Pnp1112

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp)
open Found.Pnp861 (ClrAt clr_run)
open Found.Owf4 (outBit)

structure OutAt (q : List IIns) (B O3 E : Nat) : Prop where
  cb : ClrAt q B 16 (B + 1)
  pb : inthI q (B + 1) = some (.base (.push 16 true))
  jb : inthI q (B + 2) = some (.base (.jmp E))
  co : ClrAt q O3 16 (O3 + 1)
  jo : inthI q (O3 + 1) = some (.base (.jmp E))

theorem out_acc (xs : List (List Bool)) (q : List IIns) (B O3 E : Nat) (h : OutAt q B O3 E) (x : Nat -> List Bool) :
    Exists fun y => IRuns xs q ((x 16).length + 1 + 1 + 1) B x E y /\ outBit (y 16) = true /\
      forall r, Nat.beq r 16 = false -> y r = x r := by
  obtain ⟨y1, R1, a1, k1⟩ := clr_run xs q B 16 (B + 1) h.cb (x 16) x rfl
  have R2 := irun1_push xs q (B + 1) 16 true h.pb y1
  let y2 := upd y1 16 (true :: y1 16)
  have R3 := irun1_jmp xs q (B + 2) E h.jb y2
  refine ⟨y2, iruns_seq xs q _ 1 B (B + 2) E x y2 y2 (iruns_seq xs q _ 1 B (B + 1) (B + 2) x y1 y2 R1 R2) R3, ?_,
    fun r hr => (upd_other y1 16 r _ hr).trans (k1 r hr)⟩
  show outBit (upd y1 16 (true :: y1 16) 16) = true
  rw [upd_same]
  rfl

theorem out_rej (xs : List (List Bool)) (q : List IIns) (B O3 E : Nat) (h : OutAt q B O3 E) (x : Nat -> List Bool) :
    Exists fun y => IRuns xs q ((x 16).length + 1 + 1) O3 x E y /\ outBit (y 16) = false /\
      forall r, Nat.beq r 16 = false -> y r = x r := by
  obtain ⟨y1, R1, a1, k1⟩ := clr_run xs q O3 16 (O3 + 1) h.co (x 16) x rfl
  have R2 := irun1_jmp xs q (O3 + 1) E h.jo y1
  refine ⟨y1, iruns_seq xs q _ 1 O3 (O3 + 1) E x y1 y1 R1 R2, ?_, k1⟩
  rw [a1]
  rfl

end Found.Pnp1112

#print axioms Found.Pnp1112.out_acc
#print axioms Found.Pnp1112.out_rej
