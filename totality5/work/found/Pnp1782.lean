/-
  T330 piece 1782. found/Pnp1782 -- the block-0 table facts from zero node checks (route (a)-2,
  PNP_MAP note 91 progress 433, completeness step H8): the chain of zero node checks zall_run (Pnp1485)
  is generic in its slot lists and its width register, so the block-0 facts need no new check
  program, only more slots: a slot whose node-0 address is a fixed table position reads the bits
  there. From zero bits of the pc slot at node 0 the table pc of node 0 is 0 (pc0_zero, the pc of the
  witness value of node 0, Pnp1775); from zero bits at the three skeleton field positions of node 1
  of every register (slots whose node-0 addresses are cPos psK 1 r, + s, + s + W) the table
  skeleton of node 1 is the (0, 0) skeleton (sk1_zero, through sk_zero of Pnp1780), the block-0 check
  of z0_off (Pnp1777).

  binV_bitsW0, pc0_zero, sk1_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1780
import found.Pnp1502

namespace Found.Pnp1782

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1354 (allF)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp740 (skL)

theorem binV_bitsW0 : forall W, binV (bitsW W 0) = 0
  | 0 => rfl
  | W + 1 => by
    show 2 * binV (bitsW W 0) = 0
    rw [binV_bitsW0 W]

theorem pc0_zero (xs : List (List Bool)) (k W : Nat) (ps : List Bool)
    (h : allF (rdL xs k (binV (rA ps [])) W []) = true) : Found.Pnp1502.pcTab xs k W ps 0 = 0 := by
  show binV (rdL xs k (binV (rA ps (bitsW W 0))) W []) = 0
  have e : binV (rA ps (bitsW W 0)) = binV (rA ps []) := by
    rw [Found.Pnp1343.binV_rA ps (bitsW W 0), Found.Pnp1343.binV_rA ps [], binV_bitsW0 W]
    rfl
  rw [e]
  exact Found.Pnp1778.binV_zero _ h

theorem sk1_zero (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K : Nat)
    (Z1 Z2 Z3 : Nat -> List Bool)
    (a1 : forall r, r < K -> binV (rA (Z1 r) []) = Found.Pnp1415.cPos psK 1 r)
    (a2 : forall r, r < K -> binV (rA (Z2 r) []) = Found.Pnp1415.cPos psK 1 r + s)
    (a3 : forall r, r < K -> binV (rA (Z3 r) []) = Found.Pnp1415.cPos psK 1 r + s + W)
    (z1 : forall r, r < K -> allF (rdL xs k (binV (rA (Z1 r) [])) s []) = true)
    (z2 : forall r, r < K -> allF (rdL xs k (binV (rA (Z2 r) [])) W []) = true)
    (z3 : forall r, r < K -> allF (rdL xs k (binV (rA (Z3 r) [])) W []) = true) :
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) 1 = skL (fun _ => (0, 0)) K :=
  Found.Pnp1780.sk_zero xs k psK s W W K 1
    (fun r hr => by rw [<- a1 r hr]; exact z1 r hr)
    (fun r hr => by rw [<- a2 r hr]; exact z2 r hr)
    (fun r hr => by rw [<- a3 r hr]; exact z3 r hr)

end Found.Pnp1782

#print axioms Found.Pnp1782.binV_bitsW0
#print axioms Found.Pnp1782.pc0_zero
#print axioms Found.Pnp1782.sk1_zero
