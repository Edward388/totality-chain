/-
  T330 piece 1796. found/Pnp1796 -- the true values below the goal block (route (a)-2, PNP_MAP note
  91 progress 452, completeness step H9d1e5): in the induction of ind_frameT (Pnp1790) take as table
  fact of node u that, when u >= 1, the table value reproduces itself from its predecessors (SelfR;
  the goal check gives it, goal_qcT with self_rep, Pnp1792 and Pnp1794). At the step for block j the
  frame gives SelfR u for every u < j and the true skeleton up to j; with node 0 agreeing with v2 0 up
  to reads, every node below j agrees with its true value up to reads and nodes 1 <= u < j are equal
  to it (tab_below, from tab_trueR of Pnp1795).

  SelfR, tab_below.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1795

namespace Found.Pnp1796

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2)
open Found.Pnp690 (look)
open Found.Pnp741 (prH)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1786 (RdV)

/-- The table fact of node u: from node 1 on, the table value is the block value of its predecessors. -/
def SelfR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (G : Nat -> V2) (u : Nat) : Prop :=
  forall u', u = u' + 1 -> G u = F2 mw xw p b sz c k H u (look G (prH sz k H u))

theorem tab_below (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (G : Nat -> V2) (j : Nat)
    (hH : forall u, u <= j -> H u = skT mw xw p b sz c k u)
    (h0 : RdV k (G 0) (v2 mw xw p b sz c k 0))
    (hT : forall u, u < j -> SelfR mw xw p b sz c k H G u) :
    forall u, u < j -> RdV k (G u) (v2 mw xw p b sz c k u) /\
      forall u', u = u' + 1 -> G u = v2 mw xw p b sz c k u := by
  cases j with
  | zero => exact fun u hu => nomatch hu
  | succ j' =>
    exact fun u hu => Found.Pnp1795.tab_trueR mw xw p b sz hsz hb c k hok H G j'
      (fun u' hu' => hH u' (Nat.le_succ_of_le hu')) h0
      (fun u' hu' => hT (u' + 1) (Nat.lt_succ_of_le hu') u' rfl) u (Nat.le_of_lt_succ hu)

end Found.Pnp1796

#print axioms Found.Pnp1796.tab_below
