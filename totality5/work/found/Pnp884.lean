/-
  T330 piece 884. found/Pnp884 -- the number of an address made of two blocks (route (a)-3: the
  table circuit is indexed by a time block followed by a cell block; the number of the whole
  address is the number of the time block plus 2^a times the number of the cell block).

  pow2 (a + b) = pow2 a * pow2 b (pow2_add). valB f (a + b) = valB f a + pow2 a * valB (blk f a) b
  (valB_split). So two addresses agree in number exactly when both blocks agree in number
  (valB_pair).
    * pow2_add, ar_split, valB_split, valB_pair.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp878
import found.Pnp860

namespace Found.Pnp884

open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Pnp854 (valB)
open Found.Pnp860 (blk)

theorem pow2_add (a : Nat) : forall b, pow2 (a + b) = pow2 a * pow2 b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show pow2 (a + b) + pow2 (a + b) = pow2 a * (pow2 b + pow2 b)
    rw [pow2_add a b, Nat.left_distrib]

theorem ar_split (V0 P Q V B : Nat) : V0 + P * V + P * Q * B = V0 + P * (V + Q * B) := by lib_nat

theorem valB_split (f : Nat -> Bool) (a : Nat) : forall b, valB f (a + b) = valB f a + pow2 a * valB (blk f a) b
  | 0 => by
    show valB f a = valB f a + pow2 a * 0
    rw [Nat.mul_zero, Nat.add_zero]
  | b + 1 => by
    show valB f (a + b) + pow2 (a + b) * bv (f (a + b)) = valB f a + pow2 a * (valB (blk f a) b + pow2 b * bv (f (a + b)))
    rw [valB_split f a b, pow2_add a b, ar_split]

theorem valB_pair (f g : Nat -> Bool) (a b : Nat) (h1 : valB f a = valB g a)
    (h2 : valB (blk f a) b = valB (blk g a) b) : valB f (a + b) = valB g (a + b) := by
  rw [valB_split f a b, valB_split g a b, h1, h2]

end Found.Pnp884

#print axioms Found.Pnp884.pow2_add
#print axioms Found.Pnp884.ar_split
#print axioms Found.Pnp884.valB_split
#print axioms Found.Pnp884.valB_pair
