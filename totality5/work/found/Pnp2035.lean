/-
  T330 piece 2035. found/Pnp2035 -- rdc_trueB: rdc_true (Pnp1805) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  rdc_trueB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1805
import found.Pnp2029

namespace Found.Pnp2035

set_option autoImplicit false

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp690 (look)
open Found.Pnp741 (prH prH_lt prH_loc)
open Found.Pnp743 (rdC)
open Found.Pnp1254 (skT)
open Found.Pnp1255 (valT)
open Found.Pnp1261 (v2)
open Found.Pnp1279 (vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1786 (RdV)

theorem rdc_trueB (B : Nat) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (G : Nat -> V2) (w : List (Prod Nat V2))
    (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r i : Nat) (hr : r < k)
    (hall : forall j r e w', j <= B -> r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = G e.1) (hc : CovW (prP k C) J w (j + 1))
    (hH : forall u, u <= j + 1 -> H u = skT mw xw p b sz c k u)
    (hT : forall u, u < j + 1 -> RdV k (G u) (v2 mw xw p b sz c k u))
    (hpB : (j + 1) <= B + 1) :
    rdC c sz H (mapFst (look (vw d J G w) (prP k C (j + 1)))) (j + 1) r i =
      rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r i := by
  rw [Found.Pnp1794.look_vw d (prP k C) J G w hw (j + 1) hc, Found.Pnp2029.prP_eqB sz k H C B hall (j + 1) hpB,
    prH_loc sz k H (skT mw xw p b sz c k) (j + 1) hH,
    Found.Pnp1741.rdC_vals c sz H _ (mapFst (look (v2 mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1)))) k (j + 1) r i hr
      (Found.Pnp1786.rd_look k G (v2 mw xw p b sz c k) _ (fun u hu => hT u (prH_lt sz k _ (j + 1) u hu))),
    Found.Pnp1261.mapFst_look]
  exact Found.Pnp1738.rdC_congr c sz H (skT mw xw p b sz c k) _ (j + 1) r i hH

end Found.Pnp2035

#print axioms Found.Pnp2035.rdc_trueB
