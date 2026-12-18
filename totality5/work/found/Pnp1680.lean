/-
  T330 piece 1680. found/Pnp1680 -- reading a pointer cell of the honest string (route (a)-2, PNP_MAP
  note 91 progress 329, completeness step H6l): the honest string is the pointer cells allC M Sl Vs
  (Pnp1679) over the item field list. A slot (val ps, f) of the layout with M = 2^|ps| and a node
  jv whose value is in Vs: reading the pointer rA ps jv with the width of the value gives the value
  f (binV jv) (ptr_read). This turns the read hypotheses of allA_of (Pnp1677) and of the other honest
  item lemmas into membership of slots and nodes.

  ptr_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1679

namespace Found.Pnp1680

set_option autoImplicit false

open Found.Pnp774 (strAt binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1654 (PD putAll)
open Found.Pnp1679 (Lay allC MemN ElemD)

/-- A pointer cell of the honest string is read back. -/
theorem ptr_read (xs : List (List Bool)) (k n : Nat) (g : Nat -> Bool) (Sl : Lay) (Vs : List Nat)
    (ps jv : List Bool) (f : Nat -> List Bool)
    (hs : forall p, p < n -> strAt xs k p = some (putAll (allC (Found.Pnp676.p2 ps.length) Sl Vs) g p))
    (hp : PD (allC (Found.Pnp676.p2 ps.length) Sl Vs))
    (hd : ElemD (Found.Pnp676.val ps, f) Sl) (hv : MemN (binV jv) Vs)
    (hn : binV (rA ps jv) + (f (binV jv)).length <= n) :
    rdL xs k (binV (rA ps jv)) (f (binV jv)).length [] = f (binV jv) := by
  have he := Found.Pnp1679.allC_elem _ Sl _ (binV jv) Vs hv
    (Found.Pnp1679.node_elem (Found.Pnp676.p2 ps.length) (binV jv) _ f Sl hd)
  have a : binV (rA ps jv) = Found.Pnp676.val ps + Found.Pnp676.p2 ps.length * binV jv :=
    Found.Pnp1343.binV_rA ps jv
  rw [a] at hn
  rw [a]
  exact Found.Pnp1655.tab_read xs k n g _ hs _ (f (binV jv)) hp he hn

end Found.Pnp1680

#print axioms Found.Pnp1680.ptr_read
