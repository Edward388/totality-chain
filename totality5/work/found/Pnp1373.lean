/-
  T330 piece 1373. found/Pnp1373 -- the arithmetic of the skip field with segments of size 2^s (route
  (a)-2, step (viii), PNP_MAP note 91 progress 64 design): a window start lo is stored as its low s
  bits and its high bits, lo = binV low + 2^s binV hi (least significant bit first), so its segment
  index is binV hi (seg_low, from Pnp713.segI_eq and binV_lt). When the source window start lo' has
  high bits hi' with binV hi = binV hi' + bitN d (the check selB of Pnp1372) and the skip field is
  low ++ [d], then the skip field plus the segment start of the source is lo (skip_add), so the skip
  field is lo minus that segment start (skip_sub), the form of the hypothesis hk0 of win_claim).

  binV_lt, seg_low, skip_add, skip_sub.
    * seg_low, skip_add, skip_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1372
import found.Pnp1234
import found.Pnp713

namespace Found.Pnp1373

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp1372 (bitN)

theorem binV_lt : forall l : List Bool, binV l < pw 2 l.length
  | [] => Nat.zero_lt_succ 0
  | false :: t => by
    show 2 * binV t < 2 * pw 2 t.length
    have h : binV t + 1 <= pw 2 t.length := binV_lt t
    have e : 2 * (binV t + 1) = 2 * binV t + 1 + 1 := by lib_nat
    have t2 : 2 * (binV t + 1) <= 2 * pw 2 t.length := Nat.mul_le_mul_left 2 h
    rw [e] at t2; exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ _)) t2
  | true :: t => by
    show 2 * binV t + 1 < 2 * pw 2 t.length
    have h : binV t + 1 <= pw 2 t.length := binV_lt t
    have e : 2 * (binV t + 1) = 2 * binV t + 1 + 1 := by lib_nat
    have t2 : 2 * (binV t + 1) <= 2 * pw 2 t.length := Nat.mul_le_mul_left 2 h
    rw [e] at t2; exact t2

theorem pw_pos (s : Nat) : 1 <= pw 2 s := by
  induction s with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (by show pw 2 n + pw 2 n = 2 * pw 2 n; lib_nat)))

/-- The segment index of a window start stored as low and high bits. -/
theorem seg_low (low hi : List Bool) :
    segI (pw 2 low.length) (binV low + pw 2 low.length * binV hi) = binV hi := by
  have c : pw 2 low.length * binV hi = binV hi * pw 2 low.length := Nat.mul_comm _ _
  apply Found.Pnp713.segI_eq _ (pw_pos _)
  · rw [c]; exact Nat.le_add_left _ _
  · rw [c, Nat.add_comm (binV low) _]; exact Nat.add_lt_add_left (binV_lt low) _

/-- The skip field plus the segment start of the source is the window start. -/
theorem skip_add (low hi hi' : List Bool) (d : Bool) (h : binV hi = binV hi' + bitN d) :
    binV (low ++ [d]) + binV hi' * pw 2 low.length = binV low + pw 2 low.length * binV hi := by
  rw [Found.Pnp1234.binV_app, h]
  have e : binV [d] = bitN d := by cases d <;> rfl
  rw [e]
  have g : forall (A P B D : Nat), A + P * D + B * P = A + P * (B + D) := fun A P B D => by lib_nat
  exact g _ _ _ _

/-- The skip field is the window start minus the segment start of the source. -/
theorem skip_sub (low hi lo'low hi' : List Bool) (d : Bool) (h : binV hi = binV hi' + bitN d)
    (hl : lo'low.length = low.length) :
    binV (low ++ [d]) = binV low + pw 2 low.length * binV hi -
      segI (pw 2 low.length) (binV lo'low + pw 2 low.length * binV hi') * pw 2 low.length := by
  have s := seg_low lo'low hi'
  rw [hl] at s
  rw [s, <- skip_add low hi hi' d h, Nat.add_comm, Found.Pnp1316.add_sub_l]

end Found.Pnp1373

#print axioms Found.Pnp1373.binV_lt
#print axioms Found.Pnp1373.pw_pos
#print axioms Found.Pnp1373.seg_low
#print axioms Found.Pnp1373.skip_add
#print axioms Found.Pnp1373.skip_sub
