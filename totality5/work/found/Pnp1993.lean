/-
  T330 piece 1993. found/Pnp1993 -- the key of a node is at most its window start (route (a)-2,
  concrete checker H10 step (iv), PNP_MAP note 91 progress 677): the key kk (Pnp1713) of register r at
  node v is 2^s times the number of segments between the window start beta v and the window start at
  the last contact, so it is at most 2^s segI (2^s) (beta v) <= beta v (segI_spec, Pnp707) (kk_le). So
  the key hypothesis hkv of the checker step (kk < 2^W) follows from the window start bound beta < 2^W
  (kk_lt): a size condition on the simulated run.

  mul_sub_le, kk_le, kk_lt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1713
import found.Pnp1710

namespace Found.Pnp1993

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp1249 (beta)
open Found.Pnp1713 (kk)

theorem mul_sub_le (p A B x : Nat) (hA : A * p <= x) : p * (A - B) <= x := by
  have hs := Found.Pnp1710.sub_le_add A B A (Nat.le_add_left A B)
  refine Nat.le_trans (Nat.mul_le_mul_left p hs) ?_
  rw [Nat.mul_comm]
  exact hA

theorem kk_le (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (r v : Nat)
    (h1 : 1 <= pw 2 s) : kk mw xw p b s c r v <= beta mw xw p b (pw 2 s) c r v :=
  mul_sub_le (pw 2 s) (segI (pw 2 s) (beta mw xw p b (pw 2 s) c r v)) _ _
    (Found.Pnp707.segI_spec (pw 2 s) h1 (beta mw xw p b (pw 2 s) c r v)).1

theorem kk_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (r v W : Nat)
    (h1 : 1 <= pw 2 s) (h : beta mw xw p b (pw 2 s) c r v < pw 2 W) : kk mw xw p b s c r v < pw 2 W :=
  Nat.lt_of_le_of_lt (kk_le mw xw p b s c r v h1) h

end Found.Pnp1993

#print axioms Found.Pnp1993.mul_sub_le
#print axioms Found.Pnp1993.kk_le
#print axioms Found.Pnp1993.kk_lt
