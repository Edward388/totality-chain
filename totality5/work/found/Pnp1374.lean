/-
  T330 piece 1374. found/Pnp1374 -- the arithmetic of the second skip field (route (a)-2, step (viii),
  PNP_MAP note 91 progress 66): the last toucher of segment hi + 1 starts its window in segment hi or
  hi + 1, so with high bits hi'' of its start, binV hi'' = binV hi + bitN (!d') for the top bit d' of
  the skip field zB s ++ [d'] (checked by selB, Pnp1372). Then the skip field is the end of segment
  hi, (segI lo + 1) 2^s, minus the segment start of the source (skip1_sub), the form of the
  hypothesis hk1 of win_claim. binV_zB: 0 bits have value 0).

  binV_zB, len_zB, skip1_add, skip1_sub.
    * skip1_sub.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1373
import found.Pnp1352

namespace Found.Pnp1374

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp1372 (bitN)
open Found.Pnp1352 (zB)

theorem binV_zB : forall s, binV (zB s) = 0
  | 0 => rfl
  | s + 1 => by show 2 * binV (zB s) = 0; rw [binV_zB s]

theorem len_zB : forall s, (zB s).length = s
  | 0 => rfl
  | s + 1 => congrArg Nat.succ (len_zB s)

theorem skip1_add (s : Nat) (hi hi'' : List Bool) (d : Bool) (h : binV hi'' = binV hi + bitN (!d)) :
    binV (zB s ++ [d]) + binV hi'' * pw 2 s = (binV hi + 1) * pw 2 s := by
  rw [Found.Pnp1234.binV_app, binV_zB, len_zB, h]
  cases d with
  | false =>
    show 0 + pw 2 s * 0 + (binV hi + 1) * pw 2 s = (binV hi + 1) * pw 2 s
    rw [Nat.mul_zero, Nat.zero_add]
  | true =>
    show 0 + pw 2 s * 1 + (binV hi + 0) * pw 2 s = (binV hi + 1) * pw 2 s
    have g : forall (P B : Nat), 0 + P * 1 + (B + 0) * P = (B + 1) * P := fun P B => by lib_nat
    exact g _ _

/-- The second skip field is the end of segment hi minus the segment start of the source. -/
theorem skip1_sub (low hi lo''low hi'' : List Bool) (d : Bool) (h : binV hi'' = binV hi + bitN (!d))
    (hl : lo''low.length = low.length) :
    binV (zB low.length ++ [d]) = (segI (pw 2 low.length) (binV low + pw 2 low.length * binV hi) + 1) * pw 2 low.length -
      segI (pw 2 low.length) (binV lo''low + pw 2 low.length * binV hi'') * pw 2 low.length := by
  have s1 := Found.Pnp1373.seg_low low hi
  have s2 := Found.Pnp1373.seg_low lo''low hi''
  rw [hl] at s2
  rw [s1, s2, <- skip1_add low.length hi hi'' d h, Nat.add_comm, Found.Pnp1316.add_sub_l]

end Found.Pnp1374

#print axioms Found.Pnp1374.binV_zB
#print axioms Found.Pnp1374.len_zB
#print axioms Found.Pnp1374.skip1_add
#print axioms Found.Pnp1374.skip1_sub
