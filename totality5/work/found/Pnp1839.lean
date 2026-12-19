/-
  T330 piece 1839. found/Pnp1839 -- the table fact of a node from its goal check (route (a)-2, PNP_MAP
  note 91 progress 496, completeness step H9d1e25-7d): goal_qcS (Pnp1809) leaves, for every register
  r < K, the table fact TabS of the node at the numbers its own readout fields hold. When the key field
  of register r is the bit string of the true key kk (honest z) the field number is kk itself, so the
  readout facts of all registers make the table fact TabH (Pnp1812) that item_ok reads (tabH_goal).

  tabH_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1812

namespace Found.Pnp1839

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1807 (TabS)
open Found.Pnp1812 (TabH)

theorem tabH_goal (xs : List (List Bool)) (k W K : Nat) (psC Ps : Nat -> List Bool) (jv : List Bool) (mw : Nat)
    (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (w : Nat) (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> TabS xs k W (psC r) (Ps r) jv mw xw p b (pw 2 s) c r w (binV (F r 1)) (binV (F r 0)))
    (hf0 : forall r, r < K -> F r 0 = bitsW W (Found.Pnp1713.kk mw xw p b s c r w))
    (hkv : forall r, r < K -> Found.Pnp1713.kk mw xw p b s c r w < pw 2 W) :
    TabH xs k W K psC Ps jv mw xw p b s c w := by
  intro r hr
  have h := hG r hr
  rw [hf0 r hr, binV_bitsW W _ (hkv r hr)] at h
  exact ⟨_, h⟩

end Found.Pnp1839

#print axioms Found.Pnp1839.tabH_goal
