/-
  T330 piece 2030. found/Pnp2030 -- item_eqvHB: item_eqvH (Pnp1754) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  item_eqvHB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1754
import found.Pnp2029

namespace Found.Pnp2030

set_option autoImplicit false

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp743 (Val)
open Found.Pnp744 (EqvK)
open Found.Pnp690 (look)
open Found.Pnp671 (tops)
open Found.Pnp1244 (St)
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH)
open Found.Pnp1255 (valT)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1437 (itemP)
open Found.Pnp746 (winCfg)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (lk vw)
open Found.Pnp1287 (prP)

theorem item_eqvHB (B : Nat) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (t : Nat -> V2) (w : List (Prod Nat V2))
    (C : Nat -> Nat -> Nat -> Prod Bool Nat) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK (mapFst (look (vw d J t w) (prP K C (j + 1)))) nk (C0 r) (Ps r) (fN xs k Q W 0) r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK (mapFst (look (vw d J t w) (prP K C (j + 1)))) nk (C1 r) (Ps r) (fN xs k Q W 0) r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps psK P1 P2 P1 T = true)
    (hj : binV (fN xs k Q W 0) = j + 1) (hjB : j <= B)
    (hpc : (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) (mapFst (look (vw d J t w) (prP K C (j + 1)))) (j + 1)).pc = binV (fN xs k (Q + 1 * W) W 0))
    (hsk : forall u, u <= j + 1 -> skH s K (tbT xs k psK s W W) u = skT mw xw p b (pw 2 s) c K u)
    (hall : forall j r e w', j <= B -> r < K -> e < 2 -> Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s W W)) r e (j + 1)) (j + 1)
      (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = t e.1)
    (hcov : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> J u = true \/ Exists fun a => lk w u = some a)
    (hval : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> Found.Pnp1742.ValRd K (t u).1 (valT mw xw p b (pw 2 s) c K u))
    (h0 : (t j).1.1 = (valT mw xw p b (pw 2 s) c K j).1):
    EqvK T (Found.Pnp1528.cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) (mapFst (look (vw d J t w) (prP K C (j + 1)))) (binV (fN xs k Q W 0)))
        xs k Q W T C0 C1 Ps)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) := by
  have hrd : Found.Pnp1741.ReadEq K (mapFst (look (vw d J t w) (prP K C (j + 1)))) (look (valT mw xw p b (pw 2 s) c K) (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1))) := by
    rw [Found.Pnp2029.prP_eqB (pw 2 s) K (skH s K (tbT xs k psK s W W)) C B hall (j + 1) (Nat.succ_le_succ hjB),
      Found.Pnp1752.prH_congr (pw 2 s) K _ _ (j + 1) hsk]
    exact Found.Pnp1753.hrd_of K d J t w (valT mw xw p b (pw 2 s) c K) j _ hw hcov hval h0
  exact Found.Pnp1751.item_eqv mw xw p b xs k psK s W K T hTK hW hsz hb P1 P2 C0 C1 Ps hl1 hl2 hv1 hv2 Q j c
    (mapFst (look (vw d J t w) (prP K C (j + 1)))) hc nk F0 F1 L0 L1 U0 U1 e0 e1 hacc hj hpc hsk hrd

end Found.Pnp2030

#print axioms Found.Pnp2030.item_eqvHB
