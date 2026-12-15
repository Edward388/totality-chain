/-
  T330 piece 1502. found/Pnp1502 -- the pc table (route (a)-2, PNP_MAP note 91 progress 133): the
  pc of the table value tv (Pnp1479) of node u is taken from a pc cell of the witness at the
  pointer of the node bits of u, like the own cells: pcTab u is the value of the W bits at
  rA psPc (bitsW W u). A passed pc compare (Pnp1501) for a block field jv of width W with value
  j + 1, after a block simulation that leaves onesL of the run pc in the pc register, gives the
  end pc hypothesis hpc of Pnp1492.pad_all and Pnp1496.tv_F2 with pcT := pcTab (hpc_tab).

  onesL_inj, pcTab; hpc_tab.
    * pcTab; hpc_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1501
import found.Pnp1469

namespace Found.Pnp1502

open Found.Pnp774 (binV)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp1353 (eqB)

/-- Unary counts are equal only for equal numbers. -/
theorem onesL_inj : forall a b : Nat, onesL a = onesL b -> a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h' : ([] : List Bool) = true :: onesL b := h
    exact nomatch h'
  | a + 1, 0, h => by
    have h' : true :: onesL a = ([] : List Bool) := h
    exact nomatch h'
  | a + 1, b + 1, h => congrArg Nat.succ (onesL_inj a b (List.cons.inj h).2)

/-- The pc of node u read off the pc cells of the witness. -/
def pcTab (xs : List (List Bool)) (k W : Nat) (psPc : List Bool) (u : Nat) : Nat :=
  binV (rdL xs k (binV (rA psPc (bitsW W u))) W [])

/-- The end pc hypothesis from a passed pc compare. -/
theorem hpc_tab (xs : List (List Bool)) (k W : Nat) (psPc jv : List Bool) (j pc : Nat)
    (hl : jv.length = W) (hj : binV jv = j + 1)
    (h : eqB (onesL (binV (rdL xs k (binV (rA psPc jv)) W []))) (onesL pc) = true) :
    pc = pcTab xs k W psPc (j + 1) := by
  have e := Found.Pnp1501.pceq_sound xs k W psPc jv (onesL pc) h
  have f : jv = bitsW W (j + 1) := by rw [<- hl, <- hj]; exact (bitsW_binV jv).symm
  rw [f] at e
  exact onesL_inj _ _ e

end Found.Pnp1502

#print axioms Found.Pnp1502.onesL_inj
#print axioms Found.Pnp1502.hpc_tab
