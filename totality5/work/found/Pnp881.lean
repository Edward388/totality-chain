/-
  T330 piece 881. found/Pnp881 -- a table circuit sees only the number of its address (route
  (a)-3: a copy of the table circuit fed with the bits computed by the neighbour formulas answers
  for the cell whose number is the address plus or minus one).

  A circuit that reads only its first m inputs has the same wires on any two inputs with the same
  m-bit number (tab_num). Fed with the increment bits of a block that is not all ones it has the
  wires it has at any input whose number is one more (tab_inc); fed with the decrement bits of a
  block that is not all zeros, at any input whose number is one less (tab_dec).
    * tab_num, tab_inc, tab_dec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp878
import found.Pnp872
import found.Pnp845

namespace Found.Pnp881

open Found.Pnp679 (Circ evalC)
open Found.Pnp845 (ReadsLt evalC_agree)
open Found.Pnp854 (valB allOn incB)
open Found.Pnp857 (allOff decB)
open Found.Pnp860 (blk)
open Found.Pnp872 (inc_num dec_num)
open Found.Pnp878 (valB_inj)

theorem tab_num (m : Nat) (Tb : Circ) (h : ReadsLt m Tb) (g g' : Nat -> Bool) (e : valB g m = valB g' m) :
    evalC g Tb = evalC g' Tb :=
  evalC_agree m g g' (valB_inj g g' m e) Tb h

theorem tab_inc (m : Nat) (Tb : Circ) (h : ReadsLt m Tb) (x : Nat -> Bool) (o : Nat) (hz : allOn (blk x o) m = false)
    (g' : Nat -> Bool) (e : valB g' m = valB (blk x o) m + 1) : evalC (incB (blk x o)) Tb = evalC g' Tb :=
  tab_num m Tb h _ g' ((inc_num _ m hz).trans e.symm)

theorem tab_dec (m : Nat) (Tb : Circ) (h : ReadsLt m Tb) (x : Nat -> Bool) (o : Nat) (hz : allOff (blk x o) m = false)
    (g' : Nat -> Bool) (e : valB g' m + 1 = valB (blk x o) m) : evalC (decB (blk x o)) Tb = evalC g' Tb := by
  refine tab_num m Tb h _ g' ?_
  have e2 : valB (decB (blk x o)) m + 1 = valB g' m + 1 := (dec_num _ m hz).trans e.symm
  exact Found.Pnp878.eq_cancel _ _ 1 e2

end Found.Pnp881

#print axioms Found.Pnp881.tab_num
#print axioms Found.Pnp881.tab_inc
#print axioms Found.Pnp881.tab_dec
