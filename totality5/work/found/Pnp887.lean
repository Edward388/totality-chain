/-
  T330 piece 887. found/Pnp887 -- the address of a neighbour cell (route (a)-3: a copy of the table
  circuit is fed with a time block and a cell block; for the neighbours one of the two blocks is
  the increment or the decrement of the index block and the other is copied).

  If the first a feed bits are the increment bits of the block at o1 (not all ones) and the next
  b feed bits are the bits of the block at o2, the number of the feed is
  (number at o1 + 1) + 2^a (number at o2) (feed_inc_lo). If the first a bits are copied and the next
  b are the increment bits of the block at o2 (not all ones), it is
  (number at o1) + 2^a (number at o2 + 1) (feed_inc_hi); with the decrement bits of a block that is
  not all zeros, the number plus 2^a is (number at o1) + 2^a (number at o2) (feed_dec_hi).
    * feed_inc_lo, feed_inc_hi, feed_dec_hi.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp884
import found.Pnp872

namespace Found.Pnp887

open Found.Pnp9 (pow2)
open Found.Pnp854 (valB allOn incB)
open Found.Pnp857 (allOff decB)
open Found.Pnp860 (blk)
open Found.Pnp872 (valB_congr inc_num dec_num)
open Found.Pnp884 (valB_split)

theorem feed_inc_lo (x g : Nat -> Bool) (o1 o2 a b : Nat) (hz : allOn (blk x o1) a = false)
    (hl : forall i, i < a -> g i = incB (blk x o1) i) (hh : forall i, i < b -> g (a + i) = x (o2 + i)) :
    valB g (a + b) = (valB (blk x o1) a + 1) + pow2 a * valB (blk x o2) b := by
  rw [valB_split g a b, valB_congr g (incB (blk x o1)) a hl, inc_num _ a hz,
    valB_congr (blk g a) (blk x o2) b hh]

theorem feed_inc_hi (x g : Nat -> Bool) (o1 o2 a b : Nat) (hz : allOn (blk x o2) b = false)
    (hl : forall i, i < a -> g i = x (o1 + i)) (hh : forall i, i < b -> g (a + i) = incB (blk x o2) i) :
    valB g (a + b) = valB (blk x o1) a + pow2 a * (valB (blk x o2) b + 1) := by
  rw [valB_split g a b, valB_congr g (blk x o1) a hl, valB_congr (blk g a) (incB (blk x o2)) b hh, inc_num _ b hz]

theorem feed_dec_hi (x g : Nat -> Bool) (o1 o2 a b : Nat) (hz : allOff (blk x o2) b = false)
    (hl : forall i, i < a -> g i = x (o1 + i)) (hh : forall i, i < b -> g (a + i) = decB (blk x o2) i) :
    valB g (a + b) + pow2 a = valB (blk x o1) a + pow2 a * valB (blk x o2) b := by
  rw [valB_split g a b, valB_congr g (blk x o1) a hl, valB_congr (blk g a) (decB (blk x o2)) b hh,
    ← dec_num _ b hz, Nat.left_distrib, Nat.mul_one, Nat.add_assoc]

end Found.Pnp887

#print axioms Found.Pnp887.feed_inc_lo
#print axioms Found.Pnp887.feed_inc_hi
#print axioms Found.Pnp887.feed_dec_hi
