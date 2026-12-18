/-
  T330 piece 1808. found/Pnp1808 -- one step of the true table (route (a)-2, PNP_MAP note 91 progress
  465, completeness step H9d1e12f): if the skeleton is true up to j + 1, every node below j + 1 agrees
  with its true value up to reads, and node j + 1 reproduces itself from its predecessors, then node
  j + 1 is its true value (step_true: the step of tab_trueR, Pnp1795, on its own). This gives, inside
  the goal check of block j + 1, that the own cells of node j + 1 decode to the true node value.

  step_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1795

namespace Found.Pnp1808

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2)
open Found.Pnp690 (look)
open Found.Pnp741 (prH prH_lt prH_loc)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2 F2_true)
open Found.Pnp1263 (F2_loc)
open Found.Pnp1786 (RdV f2_rdv)

theorem step_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (G : Nat -> V2) (j : Nat)
    (hH : forall u, u <= j + 1 -> H u = skT mw xw p b sz c k u)
    (hT : forall u, u < j + 1 -> RdV k (G u) (v2 mw xw p b sz c k u))
    (hG : G (j + 1) = F2 mw xw p b sz c k H (j + 1) (look G (prH sz k H (j + 1)))) :
    G (j + 1) = v2 mw xw p b sz c k (j + 1) := by
  rw [hG, f2_rdv mw xw p b sz c k hok H j G (v2 mw xw p b sz c k) (prH sz k H (j + 1))
      (fun i hi => hT i (prH_lt sz k H (j + 1) i hi)),
    F2_loc mw xw p b sz c k H (skT mw xw p b sz c k) (j + 1) hH,
    prH_loc sz k H (skT mw xw p b sz c k) (j + 1) hH]
  exact (F2_true mw xw p b sz hsz hb c k hok (j + 1)).symm

end Found.Pnp1808

#print axioms Found.Pnp1808.step_true
