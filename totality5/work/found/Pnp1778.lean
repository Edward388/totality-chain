/-
  T330 piece 1778. found/Pnp1778 -- zero cells read as the empty value (route (a)-2, PNP_MAP note 91
  progress 429, completeness step H7-g3 (ii)/(iii)): with node 0 outside J (Pnp1777) its value comes
  from the witness list (empty outputs, pc 0, Pnp1775) while the checker reads the table cells of node
  0, which the zero node check makes zero bits. Zero bits decode to cells that all read unknown, the
  same reads as the empty output list (nthC_zero), and zero bits are the number 0 (binV_zero), the pc
  of the block-0 value; so every read the checker makes at node 0 agrees with the witness value.

  nthC_zero, binV_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1354
import found.Pnp1338
import found.Pnp731

namespace Found.Pnp1778

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp731 (nthC)
open Found.Pnp1338 (decC)
open Found.Pnp1354 (allF)

theorem nthC_zero : forall (l : List Bool), allF l = true -> forall e, nthC (decC l) e = nthC [] e
  | [], _, _ => rfl
  | [false], _, _ => rfl
  | [true], h, _ => Bool.noConfusion h
  | false :: false :: _, _, 0 => rfl
  | false :: false :: l, h, e + 1 => nthC_zero l h e
  | false :: true :: _, _, _ => rfl
  | true :: _ :: _, h, _ => Bool.noConfusion h

theorem binV_zero : forall (l : List Bool), allF l = true -> binV l = 0
  | [], _ => rfl
  | false :: l, h => by
    show 2 * binV l = 0
    rw [binV_zero l h]
  | true :: _, h => Bool.noConfusion h

end Found.Pnp1778

#print axioms Found.Pnp1778.nthC_zero
#print axioms Found.Pnp1778.binV_zero
