/-
  T330 piece 1761. found/Pnp1761 -- the checker's start of an honest item is the true start, on the
  checker's own tables (route (a)-2, PNP_MAP note 91 progress 410, completeness step H6z-12b): item_eqvT
  (Pnp1756) with the checker's data (width 2 h, claims Cof of the claim pointers Wps, table pc pcTab ps)
  and its record, answer and pc hypotheses discharged: the entries of the records are in order by
  item_entC (Pnp1489; the claims are covered, checked and fixed and the zero cells hold), the records are
  answered by the fourth part of the honest item (HonI, Pnp1650), and the window pc is the item's pc field
  by win_pc (Pnp1760), node j being covered by cov_first (Pnp1528) (item_eqvC).

  item_eqvC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1756
import found.Pnp1760
import found.Pnp1489

namespace Found.Pnp1761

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

theorem item_eqvC (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s h K T : Nat) (hTK : T <= K) (hW : 1 <= 2 * h)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 Ps : Nat -> List Bool) (Wps : Nat -> List Bool) (ps psPd : List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (nT hh : Nat) (sk : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2))
    (hc : forall r, r < T -> c.regs r = []) (hTn : T <= nT)
    (m bb : Nat) (psO psG Q0 Q1 Cl : Nat -> List Bool) (Pg : List IIns) (cf : Cfg)
    (hon : HonI xs k s (2 * h) T m bb ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1
      psO psG Q0 Q1 Cl Pg Q cf)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1)
    (hcovW : CovW (prP K (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (hsk : forall u, u <= j + 1 -> skH s K (tbT xs k psK s (2 * h) (2 * h)) u = skT mw xw p b (pw 2 s) c K u)
    (hall : forall j r e w', r < K -> e < 2 ->
      Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nT Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk e.1)
    (hcov : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> J u = true \/ Exists fun a => lk w u = some a)
    (hK : K <= nT)
    (htf : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> forall r, r < K ->
      Found.Pnp1479.tvF xs k (2 * h) Ps u r = Found.Pnp1700.padV hh (Found.Pnp1251.nodeV mw xw p b (pw 2 s) c r u))
    (hpcT : Found.Pnp1502.pcTab xs k (2 * h) ps j = Found.Pnp1718.PCt mw xw p b c j)
    (hin : (St mw xw p b c (j + 1)).pc <= p.length) :
    EqvK T (Found.Pnp1528.cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (mapFst (look (vw d J (tv xs k (2 * h) nT Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk) w)
          (prP K (Cof xs k (2 * h) (2 * h) Wps) (j + 1)))) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) := by
  have E := Found.Pnp1489.item_entC xs k h s K psK nT Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk d J w hw K Wps T
    hTK hTn Q j hj hW hcovW hall hfix hza
  have hcj := Found.Pnp1528.cov_first K (Cof xs k (2 * h) (2 * h) Wps) J w j hcovW
  have hpc := Found.Pnp1760.win_pc xs k s (2 * h) T m bb ps psPd _ _ Ps psK P1 P2 P1 psO psG Q0 Q1 Cl Pg Q cf hon
    c (pw 2 s) K nT (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Cof xs k (2 * h) (2 * h) Wps) d J Ps sk w j hj hw hcj
  exact Found.Pnp1756.item_eqvT mw xw p b xs k psK s (2 * h) K T hTK hW hsz hb P1 P2 (fun r => Wps (2 * r + 0))
    (fun r => Wps (2 * r + 1)) Ps hl1 hl2 hv1 hv2 Q j c d J nT hh Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk w
    (Cof xs k (2 * h) (2 * h) Wps) hc nT
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2)
    (fun r hr => E r hr 0 (Nat.zero_lt_succ 1)) (fun r hr => E r hr 1 (Nat.lt_succ_self 1))
    hon.2.2.2.1 hj hpc hsk hall hw hcov hK htf hpcT hin

end Found.Pnp1761

#print axioms Found.Pnp1761.item_eqvC
