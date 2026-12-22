/-
  T330 piece 2434. found/Pnp2434 -- the S5 bridge (chain step 5).

  s5_of_nof: an NP_RM language L whose length-n slices meet NofGoal at every code-length polynomial, depth and modulus
  (the hypothesis of LibAccNofBind.nof_not_inaccD, window 4) witnesses S5 (Pnp2329), and with it S5f.
    * s5_of_nof, s5f_of_nof.
  CIC dependence: none.
-/
import found.Pnp2433
import lib.acc.AccNofBind

namespace Found.Pnp2434

set_option autoImplicit false

open LibAccNofGoal
open LibAccConvModel (Km Sm)
open LibAccNofInAccD (Fn)

theorem s5_of_nof (L : List Bool -> Bool) (hL : Found.Owf4.InNPrm L)
    (hall : forall (e : Found.Pnp3.PE) (d M : Nat), Exists fun n => Exists fun part =>
      NofGoal part (Fn L n) (Km n (M + 2) (d + 1)) (Sm n (M + 2) (d + 1)) (3 * Found.Pnp3.pe e n)) :
    Found.Pnp2329.S5 :=
  ⟨L, hL, LibAccNofBind.nof_not_inaccD L hall⟩

theorem s5f_of_nof (L : List Bool -> Bool) (hL : Found.Owf4.InNPrm L)
    (hall : forall (e : Found.Pnp3.PE) (d M : Nat), Exists fun n => Exists fun part =>
      NofGoal part (Fn L n) (Km n (M + 2) (d + 1)) (Sm n (M + 2) (d + 1)) (3 * Found.Pnp3.pe e n)) :
    Found.Pnp2329.S5f :=
  Found.Pnp2329.s5_s5f (s5_of_nof L hL hall)

end Found.Pnp2434

#print axioms Found.Pnp2434.s5_of_nof
#print axioms Found.Pnp2434.s5f_of_nof
