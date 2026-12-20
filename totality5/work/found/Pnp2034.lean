/-
  T330 piece 2034. found/Pnp2034 -- self_repB: self_rep (Pnp1794) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  look_vw, self_repB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1794
import found.Pnp2029

namespace Found.Pnp2034

set_option autoImplicit false

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp752 (V2)
open Found.Pnp690 (look look_congr)
open Found.Pnp741 (prH)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)

theorem look_vw (d : V2) (pr : Nat -> List Nat) (J : Nat -> Bool) (G : Nat -> V2) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = G e.1) (i : Nat) (hc : CovW pr J w i) :
    look (vw d J G w) (pr i) = look G (pr i) :=
  look_congr _ _ (pr i) (fun u hu => Found.Pnp1479.vw_tv d J G w hw u (by
    cases hJ : J u with
    | true => exact Or.inl rfl
    | false => exact Or.inr (hc u hu hJ)))

theorem self_repB (B : Nat) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (G : Nat -> V2) (w : List (Prod Nat V2))
    (C : Nat -> Nat -> Nat -> Prod Bool Nat)
    (hall : forall j r e w', j <= B -> r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = G e.1) (i : Nat) (hc : CovW (prP k C) J w i)
    (hg : G i = F2 mw xw p b sz c k H i (look (vw d J G w) (prP k C i)))
    (hpB : i <= B + 1) :
    G i = F2 mw xw p b sz c k H i (look G (prH sz k H i)) := by
  rw [hg, look_vw d (prP k C) J G w hw i hc, Found.Pnp2029.prP_eqB sz k H C B hall i hpB]

end Found.Pnp2034

#print axioms Found.Pnp2034.look_vw
#print axioms Found.Pnp2034.self_repB
