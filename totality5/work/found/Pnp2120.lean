/-
  T330 piece 2120. found/Pnp2120 -- the low W bits of a register (route (a)-2, concrete checker H10 step
  (v), part (E6) F4): the last-toucher test reads the claim cell of the register r and the slot bit e at
  the address rA (Wps (2 r + e)) (bitsW W (j + 1)) (Cof, Pnp1471), for any number j. A front branch holds
  j + 1 in a register l of any length; the copy gadget TkAt (Pnp1295) takes its top W bits tk W l, and
  bitsW W (binV l) has the same value (bw_tk). Since the address only depends on the value of the bits
  after the constant prefix (binV_rA, Pnp1343), the address read from tk W (incL l) is the address of Cof
  for j = binV l (cof_addr).

  bw_tk, rA_congr, cof_addr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1469
import found.Pnp1782
import found.Pnp1343
import found.Pnp1295

namespace Found.Pnp2120

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1385 (bitsW)
open Found.Pnp1234 (tk)
open Found.Pnp1294 (rA)

theorem bw_tk : forall (W : Nat) (l : List Bool), binV (bitsW W (binV l)) = binV (tk W l)
  | 0, _ => rfl
  | W + 1, [] => Found.Pnp1782.binV_bitsW0 (W + 1)
  | W + 1, false :: t => by
    show binV (bitsW (W + 1) (2 * binV t)) = 2 * binV (tk W t)
    show binV ((Found.Pnp1385.hlf (2 * binV t)).2 :: bitsW W (Found.Pnp1385.hlf (2 * binV t)).1) = 2 * binV (tk W t)
    rw [Found.Pnp1469.hlf_even (binV t)]
    show 2 * binV (bitsW W (binV t)) = 2 * binV (tk W t)
    rw [bw_tk W t]
  | W + 1, true :: t => by
    show binV (bitsW (W + 1) (2 * binV t + 1)) = 2 * binV (tk W t) + 1
    show binV ((Found.Pnp1385.hlf (2 * binV t + 1)).2 :: bitsW W (Found.Pnp1385.hlf (2 * binV t + 1)).1) = 2 * binV (tk W t) + 1
    rw [Found.Pnp1469.hlf_odd (binV t)]
    show 2 * binV (bitsW W (binV t)) + 1 = 2 * binV (tk W t) + 1
    rw [bw_tk W t]

theorem rA_congr (u a b : List Bool) (h : binV a = binV b) : binV (rA u a) = binV (rA u b) := by
  rw [Found.Pnp1343.binV_rA u a, Found.Pnp1343.binV_rA u b, h]

/-- The claim cell address of Cof for j = binV l, read from the top W bits of incL l. -/
theorem cof_addr (u l : List Bool) (W : Nat) :
    binV (rA u (bitsW W (binV l + 1))) = binV (rA u (tk W (Found.Pnp779.incL l))) := by
  apply rA_congr
  rw [<- Found.Pnp779.binV_inc l]
  exact bw_tk W (Found.Pnp779.incL l)

end Found.Pnp2120

#print axioms Found.Pnp2120.bw_tk
#print axioms Found.Pnp2120.rA_congr
#print axioms Found.Pnp2120.cof_addr
