/-
  T330 piece 1762. found/Pnp1762 -- the checker's configuration cfQ of an honest item is the true start
  (route (a)-2, PNP_MAP note 91 progress 411, completeness step H6z-13a): the configuration the checker
  rebuilds for the item at Q, cfQ (Pnp1607), is cfV at the item's node j + 1 (cfQ_eq), the rebuilt start
  over the witness list wOf of the items (Pnp1466). Every witness entry carries the table value of its
  node (hw_wOf, Pnp1492), so item_eqvC (Pnp1761) applies with the claim register count equal to the
  register count K, and cfQ agrees with the true start tops (pw 2 s) (St (j + 1)) on the pc and the
  registers below T (cfQ_eqv).

  cfQ_eqv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1761
import found.Pnp1492
import found.Pnp1607

namespace Found.Pnp1762

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp690 (look)
open Found.Pnp744 (EqvK)
open Found.Pnp671 (tops)
open Found.Pnp1244 (St)
open Found.Pnp1254 (skT)
open Found.Pnp741 (prH)
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1287 (prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1650 (HonI)
open Found.Pnp746 (winCfg)

theorem cfQ_eqv (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s h K T : Nat) (hTK : T <= K) (hW : 1 <= 2 * h)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 Ps : Nat -> List Bool) (Wps : Nat -> List Bool) (ps psPd : List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (hh n : Nat) (jf : Nat -> Nat)
    (hc : forall r, r < T -> c.regs r = [])
    (m bb : Nat) (psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (cf : Cfg)
    (hon : HonI xs k s (2 * h) T m bb ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1
      psO psG Q0 Q1 Cl Pg Q cf)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1)
    (hcovW : CovW (prP K (Cof xs k (2 * h) (2 * h) Wps)) J (Found.Pnp1466.wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) K Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) (jf i + 1)) n) (j + 1))
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (hsk : forall u, u <= j + 1 -> skH s K (tbT xs k psK s (2 * h) (2 * h)) u = skT mw xw p b (pw 2 s) c K u)
    (hall : forall j r e w', r < K -> e < 2 ->
      Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hcov : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> J u = true \/ Exists fun a => lk (Found.Pnp1466.wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) K Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) (jf i + 1)) n) u = some a)
    (htf : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> forall r, r < K ->
      Found.Pnp1479.tvF xs k (2 * h) Ps u r = Found.Pnp1700.padV hh (Found.Pnp1251.nodeV mw xw p b (pw 2 s) c r u))
    (hpcT : Found.Pnp1502.pcTab xs k (2 * h) ps j = Found.Pnp1718.PCt mw xw p b c j)
    (hin : (St mw xw p b c (j + 1)).pc <= p.length) :
    EqvK T (Found.Pnp1607.cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J K Wps T n
        (fun i => jf i) c Q)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) := by
  rw [Found.Pnp1607.cfQ_eq xs k h s K psK K Ps ps _ d J K Wps T n _ c Q j hj]
  exact Found.Pnp1761.item_eqvC mw xw p b xs k psK s h K T hTK hW hsz hb P1 P2 Ps Wps ps psPd hl1 hl2 hv1 hv2 Q j c d J K hh
    (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) _ hc hTK m bb psO psG Q0 Q1 Cl Pg cf hon hj hcovW hfix hza
    hsk hall (Found.Pnp1492.hw_wOf (fun i => jf i + 1) _ n) hcov (Nat.le_refl K) htf hpcT hin

end Found.Pnp1762

#print axioms Found.Pnp1762.cfQ_eqv
