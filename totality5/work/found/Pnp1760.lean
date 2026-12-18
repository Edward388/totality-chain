/-
  T330 piece 1760. found/Pnp1760 -- the rebuilt window starts at the item's pc (route (a)-2, PNP_MAP
  note 91 progress 409, completeness step H6z-12a): the window of block j + 1 takes its pc from the first
  predecessor value (winCfg, Pnp746), the witness value of node j over the claimed list
  prP K C (j + 1) = j :: .. (Pnp1287). When node j is covered, that is the table value, whose pc is the pc
  table at j (pcTab, Pnp1502). An honest item (HonI, Pnp1650) of node j + 1 has the predecessor field j
  and reads its pc field from the pc table at that predecessor, so the window pc is the item's pc field
  (win_pc), the pc hypothesis of item_eqvT (Pnp1756).

  win_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1756
import found.Pnp1650
import found.Pnp1502

namespace Found.Pnp1760

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (lk vw)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1650 (HonI)
open Found.Pnp746 (winCfg)

theorem win_pc (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (Q : Nat) (cf : Cfg)
    (hon : HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q cf)
    (c : Cfg) (sz K nT : Nat) (H : Nat -> List (Prod Nat Nat)) (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (d : V2) (J : Nat -> Bool) (Pt : Nat -> List Bool) (sk : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2)) (j : Nat)
    (hj : binV (fN xs k Q W 0) = j + 1)
    (hw : forall e, e ∈ w -> e.2 = Found.Pnp1479.tv xs k W nT Pt (Found.Pnp1502.pcTab xs k W ps) sk e.1)
    (hcj : J j = true \/ Exists fun a => lk w j = some a) :
    (winCfg c sz H (mapFst (look (vw d J (Found.Pnp1479.tv xs k W nT Pt (Found.Pnp1502.pcTab xs k W ps) sk) w)
      (prP K C (j + 1)))) (j + 1)).pc = binV (fN xs k (Q + 1 * W) W 0) := by
  obtain ⟨a1, a2, _⟩ := hon
  show (vw d J (Found.Pnp1479.tv xs k W nT Pt (Found.Pnp1502.pcTab xs k W ps) sk) w j).1.1 = _
  rw [Found.Pnp1479.vw_tv d J _ w hw j hcj]
  show binV (rdL xs k (binV (rA ps (bitsW W j))) W []) = _
  have e1 : binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) = j := by
    rw [hj] at a1; exact Nat.succ.inj a1.symm
  have e2 : rdL xs k (binV (rA psPd (fN xs k Q W 0))) W [] = bitsW W j := by
    have q := Found.Pnp1469.bitsW_binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W [])
    rw [Found.Pnp1339.len_rdL, e1] at q
    exact q.symm
  rw [<- e2]
  exact a2

end Found.Pnp1760

#print axioms Found.Pnp1760.win_pc
