/-
  T330 piece 1764. found/Pnp1764 -- the honest items at the true starts of their nodes (route (a)-2,
  PNP_MAP note 91 progress 413, completeness step H6z-14a): the honest layout (hon_allI, Pnp1727) gives
  every item i of the predecessor list L with node field bitsW W (nthN L i + 1) and honest at the true
  start tops sz (St (binV (node field))). When the node numbers are below 2^W the node field reads back
  as nthN L i + 1 (binV_bitsW, Pnp1385), which is the form chk_honC (Pnp1763) asks for (hA_conv).

  hA_conv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650
import found.Pnp1726
import found.Pnp1244
import found.Pnp671

namespace Found.Pnp1764

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1650 (HonI)
open Found.Pnp1726 (nthN)
open Found.Pnp671 (tops)
open Found.Pnp1244 (St)

theorem hA_conv (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (Q n sz : Nat) (L : List Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb : Nat) (c : Cfg)
    (hw : forall i, i < n -> nthN L i + 1 < pw 2 W)
    (H : forall i, i < n -> fN xs k (Q + i * itemL W T) W 0 = bitsW W (nthN L i + 1) /\
      HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T)
        (tops sz (St mw xw p bb c (binV (fN xs k (Q + i * itemL W T) W 0))))) :
    forall i, i < n -> fN xs k (Q + i * itemL W T) W 0 = bitsW W (nthN L i + 1) /\
      HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T)
        (tops sz (St mw xw p bb c (nthN L i + 1))) := by
  intro i hi
  obtain ⟨h1, h2⟩ := H i hi
  refine ⟨h1, ?_⟩
  rw [h1, Found.Pnp1385.binV_bitsW W _ (hw i hi)] at h2
  exact h2

end Found.Pnp1764

#print axioms Found.Pnp1764.hA_conv
