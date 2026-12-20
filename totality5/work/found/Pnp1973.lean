/-
  T330 piece 1973. found/Pnp1973 -- the shifted position lists of the checker step (route (a)-2, concrete
  checker H10-m, parameter step): the step chk_stepW (Pnp1960) and chk_full (Pnp1972) take position lists
  P1 r and P2 r of the same length as psK r with values val (psK r) + s and val (psK r) + s + W (hl1, hl2,
  hv1, hv2). P1f and P2f write these values in L big-endian bits (bin, Pnp686); with every psK r of length L
  and val (psK r) + s + W below 2^L the four facts hold (p1_len, p2_len, p1_val, p2_val).

  P1f, P2f, p1_len, p2_len, p1_val, p2_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp686

namespace Found.Pnp1973

set_option autoImplicit false

open Found.Pnp676 (val p2)
open Found.Pnp686 (bin len_bin val_bin)

def P1f (L s : Nat) (psK : Nat -> List Bool) (r : Nat) : List Bool := bin L (val (psK r) + s)

def P2f (L s W : Nat) (psK : Nat -> List Bool) (r : Nat) : List Bool := bin L (val (psK r) + s + W)

theorem p1_len (L s : Nat) (psK : Nat -> List Bool) (hw : forall r, (psK r).length = L) :
    forall r, (P1f L s psK r).length = (psK r).length := fun r => by
  unfold P1f
  rw [len_bin, hw r]

theorem p2_len (L s W : Nat) (psK : Nat -> List Bool) (hw : forall r, (psK r).length = L) :
    forall r, (P2f L s W psK r).length = (psK r).length := fun r => by
  unfold P2f
  rw [len_bin, hw r]

theorem p1_val (L s W : Nat) (psK : Nat -> List Bool) (hb : forall r, val (psK r) + s + W < p2 L) :
    forall r, val (P1f L s psK r) = val (psK r) + s := fun r =>
  val_bin L _ (Nat.lt_of_le_of_lt (Nat.le_add_right (val (psK r) + s) W) (hb r))

theorem p2_val (L s W : Nat) (psK : Nat -> List Bool) (hb : forall r, val (psK r) + s + W < p2 L) :
    forall r, val (P2f L s W psK r) = val (psK r) + s + W := fun r =>
  val_bin L _ (hb r)

end Found.Pnp1973

#print axioms Found.Pnp1973.P1f
#print axioms Found.Pnp1973.P2f
#print axioms Found.Pnp1973.p1_len
#print axioms Found.Pnp1973.p2_len
#print axioms Found.Pnp1973.p1_val
#print axioms Found.Pnp1973.p2_val
