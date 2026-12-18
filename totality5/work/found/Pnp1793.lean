/-
  T330 piece 1793. found/Pnp1793 -- a table that every node reproduces from its predecessors is the
  true table (route (a)-2, PNP_MAP note 91 progress 449, completeness step H9d1e2): if the skeleton H
  is true up to j and every node u <= j of a table G satisfies G u = F2 H u (the values of G at the
  predecessors of u), then G u is the true value v2 u for every u <= j (tab_true). By strong induction
  (bnd_ind, Pnp1765): the predecessors of u are below u (prH_lt), so their values are true, and
  F2 on the true skeleton and true predecessor values is v2 (F2_loc, prH_loc, F2_true).

  tab_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1765
import found.Pnp1263

namespace Found.Pnp1793

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2)
open Found.Pnp690 (look look_congr)
open Found.Pnp741 (prH prH_lt prH_loc)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2 F2_true)
open Found.Pnp1263 (F2_loc)

theorem tab_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (G : Nat -> V2) (j : Nat)
    (hH : forall u, u <= j -> H u = skT mw xw p b sz c k u)
    (hG : forall u, u <= j -> G u = F2 mw xw p b sz c k H u (look G (prH sz k H u))) :
    forall u, u <= j -> G u = v2 mw xw p b sz c k u :=
  fun u hu => Found.Pnp1765.bnd_ind (j + 1) (fun u => G u = v2 mw xw p b sz c k u) (fun u hu ih => by
    have hu' : u <= j := Nat.le_of_lt_succ hu
    have hH' : forall m, m <= u -> H m = skT mw xw p b sz c k m := fun m hm => hH m (Nat.le_trans hm hu')
    rw [hG u hu', look_congr G (v2 mw xw p b sz c k) (prH sz k H u) (fun i hi => ih i (prH_lt sz k H u i hi)),
      F2_loc mw xw p b sz c k H (skT mw xw p b sz c k) u hH', prH_loc sz k H (skT mw xw p b sz c k) u hH']
    exact (F2_true mw xw p b sz hsz hb c k hok u).symm) u (Nat.lt_succ_of_le hu)

end Found.Pnp1793

#print axioms Found.Pnp1793.tab_true
