/-
  T330 piece 1119. found/Pnp1119 -- the setup state is a start state of the universal checker
  (route (a)-2, PNP_MAP note 90: when the header constant is c = c' + 1, the state left by the
  setup stage of Pnp1118 satisfies the start condition StartOk w (T' + 1) of Pnp987 and the loop
  invariant LInv 30 31 32 2 33 34 w y 0 of Pnp951 together with register 34 = T' + 1, with
  T' = c' + a * |x|, which is the precondition of Pnp1095).

  start_of_setup.
    * start_of_setup.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1118
import found.Pnp1095

namespace Found.Pnp1119

open Found.Pnp810 (trs)
open Found.Pnp987 (StartOk NilR)
open Found.Pnp951 (LInv)

theorem start_of_setup (w T' : Nat) (y : Nat -> List Bool) (h2 : y 2 = trs w) (h19 : y 19 = trs (T' + 1))
    (h34 : y 34 = trs (T' + 1)) (hN : forall r, NilR r = true -> y r = []) (h30 : y 30 = []) (h31 : y 31 = [])
    (h32 : y 32 = []) (h33 : y 33 = []) :
    StartOk w (T' + 1) y /\ (LInv 30 31 32 2 33 34 w y 0 y /\ y 34 = trs (T' + 1)) := by
  refine ⟨⟨h2, h19, hN⟩, ⟨⟨?_, h31, h32, h2, h33⟩, fun _ _ _ _ _ _ => rfl⟩, h34⟩
  rw [h30, Nat.zero_mul]
  rfl

end Found.Pnp1119

#print axioms Found.Pnp1119.start_of_setup
