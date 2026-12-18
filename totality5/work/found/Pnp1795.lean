/-
  T330 piece 1795. found/Pnp1795 -- the self-reproducing table up to reads (route (a)-2, PNP_MAP
  note 91 progress 451, completeness step H9d1e4): the checker's table at node 0 holds zero cells,
  which decode to unknown cells rather than the true empty output, so it agrees with the true value
  v2 0 only up to reads (RdV, Pnp1786). Block values read their predecessors only through reads
  (f2_rdv), so tab_true (Pnp1793) holds in that form: if node 0 agrees with v2 0 up to reads, the
  skeleton is true up to j and every node 1 <= u <= j reproduces itself from its predecessors, then
  every node u <= j agrees with v2 u up to reads, and nodes u >= 1 are equal to v2 u (tab_trueR).

  tab_trueR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1793
import found.Pnp1786

namespace Found.Pnp1795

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
open Found.Pnp1786 (RdV rdv_refl f2_rdv)

theorem tab_trueR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (G : Nat -> V2) (j : Nat)
    (hH : forall u, u <= j -> H u = skT mw xw p b sz c k u)
    (h0 : RdV k (G 0) (v2 mw xw p b sz c k 0))
    (hG : forall u, u + 1 <= j -> G (u + 1) = F2 mw xw p b sz c k H (u + 1) (look G (prH sz k H (u + 1)))) :
    forall u, u <= j -> RdV k (G u) (v2 mw xw p b sz c k u) /\
      forall u', u = u' + 1 -> G u = v2 mw xw p b sz c k u :=
  fun u hu => Found.Pnp1765.bnd_ind (j + 1) (fun u => RdV k (G u) (v2 mw xw p b sz c k u) /\
      forall u', u = u' + 1 -> G u = v2 mw xw p b sz c k u) (fun u hu ih => by
    cases u with
    | zero => exact ⟨h0, fun u' e => Nat.noConfusion e⟩
    | succ u' =>
      have hu' : u' + 1 <= j := Nat.le_of_lt_succ hu
      have hH' : forall m, m <= u' + 1 -> H m = skT mw xw p b sz c k m := fun m hm => hH m (Nat.le_trans hm hu')
      have e : G (u' + 1) = v2 mw xw p b sz c k (u' + 1) := by
        rw [hG u' hu', f2_rdv mw xw p b sz c k hok H u' G (v2 mw xw p b sz c k) (prH sz k H (u' + 1))
            (fun i hi => (ih i (prH_lt sz k H (u' + 1) i hi)).1),
          F2_loc mw xw p b sz c k H (skT mw xw p b sz c k) (u' + 1) hH',
          prH_loc sz k H (skT mw xw p b sz c k) (u' + 1) hH']
        exact (F2_true mw xw p b sz hsz hb c k hok (u' + 1)).symm
      exact ⟨by rw [e]; exact rdv_refl k _, fun _ _ => e⟩) u (Nat.lt_succ_of_le hu)

end Found.Pnp1795

#print axioms Found.Pnp1795.tab_trueR
