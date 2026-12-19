/-
  T330 piece 1872. found/Pnp1872 -- the predecessor cell of a node from its goal check (route (a)-2,
  PNP_MAP note 91 progress 532, completeness step H9d1e25-8m): the goal check of block v reads its node
  field Q (value v, width W) and the predecessor cell of that node in the pc-predecessor table psPd,
  and checks that the node is one more than the predecessor (hd of goal_qcR, Pnp1560). A field read of
  width W is the W-bit code of its value (len_rdL, bitsW_binV), so the predecessor cell at the node
  bits bitsW W v holds v - 1 (pd_goal): the predecessor conjunct of the table fact TF v (Pnp1870).

  fN_bits, pd_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1560
import found.Pnp1469

namespace Found.Pnp1872

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)

theorem fN_bits (xs : List (List Bool)) (k Q W v : Nat) (hj : binV (fN xs k Q W 0) = v) :
    fN xs k Q W 0 = bitsW W v := by
  have t := Found.Pnp1469.bitsW_binV (fN xs k Q W 0)
  have hl : (fN xs k Q W 0).length = W := Found.Pnp1339.len_rdL xs k _ W
  rw [hl, hj] at t
  exact t.symm

theorem pd_goal (xs : List (List Bool)) (k Q W v : Nat) (psPd : List Bool) (hj : binV (fN xs k Q W 0) = v)
    (hd : binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1) :
    v = binV (rdL xs k (binV (rA psPd (bitsW W v))) W []) + 1 := by
  rw [<- fN_bits xs k Q W v hj, <- hj]
  exact hd

end Found.Pnp1872

#print axioms Found.Pnp1872.fN_bits
#print axioms Found.Pnp1872.pd_goal
