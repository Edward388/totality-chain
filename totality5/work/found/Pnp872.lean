/-
  T330 piece 872. found/Pnp872 -- the numbers computed by the neighbour formulas (route (a)-3: the
  check circuit reads the cells at t + 1 and at j - 1, j + 1 of a tableau; the formulas of Pnp860
  on the t block and on the j block compute these numbers in binary).

  valB depends only on the bits below n (valB_congr). If the block at o is not all ones below n,
  the bits of the increment formulas on it are the number of the block plus one (ev_inc_num); if it
  is not all zeros, the bits of the decrement formulas are the number minus one, written as
  value + 1 = number (ev_dec_num).
    * valB_congr, inc_num, dec_num, ev_inc_num, ev_dec_num.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp860

namespace Found.Pnp872

open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (rdV)
open Found.Pnp830 (renF)
open Found.Pnp854 (valB allOn incB incF inc_val)
open Found.Pnp857 (allOff decB decF dec_val)
open Found.Pnp860 (shV blk ev_incB_at ev_decB_at)

theorem valB_congr (f g : Nat -> Bool) : forall n, (forall i, i < n -> f i = g i) -> valB f n = valB g n
  | 0, _ => rfl
  | n + 1, h => by
    show valB f n + pow2 n * bv (f n) = valB g n + pow2 n * bv (g n)
    rw [valB_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem inc_num (x : Nat -> Bool) (n : Nat) (h : allOn x n = false) : valB (incB x) n = valB x n + 1 := by
  have e := inc_val x n
  rw [h] at e
  have e2 : valB (incB x) n + pow2 n * bv false = valB (incB x) n := Nat.add_zero _
  rw [e2] at e
  exact e

theorem dec_num (x : Nat -> Bool) (n : Nat) (h : allOff x n = false) : valB (decB x) n + 1 = valB x n := by
  have e := dec_val x n
  rw [h] at e
  exact e

theorem ev_inc_num (x : Nat -> Bool) (vs : List Bool) (o n : Nat) (h : allOn (blk x o) n = false) :
    valB (fun i => evV (rdV x vs) (renF (shV o) (incF i))) n = valB (blk x o) n + 1 := by
  rw [valB_congr _ (incB (blk x o)) n (fun i _ => ev_incB_at x vs o i)]
  exact inc_num _ n h

theorem ev_dec_num (x : Nat -> Bool) (vs : List Bool) (o n : Nat) (h : allOff (blk x o) n = false) :
    valB (fun i => evV (rdV x vs) (renF (shV o) (decF i))) n + 1 = valB (blk x o) n := by
  rw [valB_congr _ (decB (blk x o)) n (fun i _ => ev_decB_at x vs o i)]
  exact dec_num _ n h

end Found.Pnp872

#print axioms Found.Pnp872.valB_congr
#print axioms Found.Pnp872.inc_num
#print axioms Found.Pnp872.dec_num
#print axioms Found.Pnp872.ev_inc_num
#print axioms Found.Pnp872.ev_dec_num
