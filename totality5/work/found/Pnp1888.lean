/-
  T330 piece 1888. found/Pnp1888 -- the checker's start of an item is the true start, with the table
  values read like the true values (route (a)-2, PNP_MAP note 91 progress 551, completeness step
  H9d1e25-9d): item_eqvT, item_eqvC and cfQ_eqv (Pnp1756, Pnp1761, Pnp1762) asked that the value cells
  of the predecessor nodes be the padded true cell lists (htf), but use it only through tv_rd (Pnp1755)
  to get that the table values read like the true values (ValRd, Pnp1742). The table fact TFH
  (Pnp1877) gives that reading agreement directly (the second half of RdV, Pnp1786), also at node 0,
  whose cells are not the true ones. So here the three are restated with the reading agreement hrd in
  place of htf (item_eqvTR, item_eqvCR, cfQ_eqvR).

  item_eqvTR, item_eqvCR, cfQ_eqvR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1754
import found.Pnp1760
import found.Pnp1489
import found.Pnp1492
import found.Pnp1607
import found.Pnp1756

namespace Found.Pnp1888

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
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1650 (HonI)

theorem item_eqvTR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K T : Nat) (hTK : T <= K) (hW : 1 <= W)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 C0 C1 Ps : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + W)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (nT : Nat) (Pt : Nat -> List Bool) (pcT : Nat -> Nat) (sk : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2))
    (C : Nat -> Nat -> Nat -> Prod Bool Nat) (hc : forall r, r < T -> c.regs r = []) (nk : Nat)
    (F0 F1 : Nat -> Bool) (L0 L1 : Nat -> List Bool) (U0 U1 : Nat -> Nat)
    (e0 : forall r, r < T -> EntOk xs k W s K psK (mapFst (look (vw d J (Found.Pnp1479.tv xs k W nT Pt pcT sk) w) (prP K C (j + 1)))) nk (C0 r) (Ps r) (fN xs k Q W 0) r 0 (F0 r) (L0 r) (U0 r))
    (e1 : forall r, r < T -> EntOk xs k W s K psK (mapFst (look (vw d J (Found.Pnp1479.tv xs k W nT Pt pcT sk) w) (prP K C (j + 1)))) nk (C1 r) (Ps r) (fN xs k Q W 0) r 1 (F1 r) (L1 r) (U1 r))
    (hacc : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps psK P1 P2 P1 T = true)
    (hj : binV (fN xs k Q W 0) = j + 1)
    (hpc : (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) (mapFst (look (vw d J (Found.Pnp1479.tv xs k W nT Pt pcT sk) w) (prP K C (j + 1)))) (j + 1)).pc = binV (fN xs k (Q + 1 * W) W 0))
    (hsk : forall u, u <= j + 1 -> skH s K (tbT xs k psK s W W) u = skT mw xw p b (pw 2 s) c K u)
    (hall : forall j r e w', r < K -> e < 2 -> Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s W W)) r e (j + 1)) (j + 1)
      (C (j + 1) r e).1 (C (j + 1) r e).2 w')
    (hw : forall e, e ∈ w -> e.2 = (Found.Pnp1479.tv xs k W nT Pt pcT sk) e.1)
    (hcov : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> J u = true \/ Exists fun a => lk w u = some a)
    (hrd : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> Found.Pnp1742.ValRd K (Found.Pnp1479.tv xs k W nT Pt pcT sk u).1 (Found.Pnp1255.valT mw xw p b (pw 2 s) c K u))
    (hpcT : pcT j = Found.Pnp1718.PCt mw xw p b c j) (hin : (St mw xw p b c (j + 1)).pc <= p.length):
    EqvK T (Found.Pnp1528.cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) (mapFst (look (vw d J (Found.Pnp1479.tv xs k W nT Pt pcT sk) w) (prP K C (j + 1)))) (binV (fN xs k Q W 0)))
        xs k Q W T C0 C1 Ps)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) :=
  Found.Pnp1754.item_eqvH mw xw p b xs k psK s W K T hTK hW hsz hb P1 P2 C0 C1 Ps hl1 hl2 hv1 hv2 Q j c d J (Found.Pnp1479.tv xs k W nT Pt pcT sk) w C hc nk F0 F1 L0 L1 U0 U1 e0 e1 hacc hj hpc hsk hall hw hcov hrd (Found.Pnp1755.tv_pc mw xw p b (pw 2 s) c xs k W nT K Pt pcT sk j hpcT hin)

theorem item_eqvCR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s h K T : Nat) (hTK : T <= K) (hW : 1 <= 2 * h)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 Ps : Nat -> List Bool) (Wps : Nat -> List Bool) (ps psPd : List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (nT : Nat) (sk : Nat -> List (Prod Nat Nat)) (w : List (Prod Nat V2))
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
    (hrd : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> Found.Pnp1742.ValRd K (tv xs k (2 * h) nT Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk u).1 (Found.Pnp1255.valT mw xw p b (pw 2 s) c K u))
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
  exact item_eqvTR mw xw p b xs k psK s (2 * h) K T hTK hW hsz hb P1 P2 (fun r => Wps (2 * r + 0))
    (fun r => Wps (2 * r + 1)) Ps hl1 hl2 hv1 hv2 Q j c d J nT Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) sk w
    (Cof xs k (2 * h) (2 * h) Wps) hc nT
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).1)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 0)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (rdL xs k (binV (rA (Wps (2 * r + 1)) (fN xs k Q (2 * h) 0))) (2 * h) []).tail)
    (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2) (fun r => (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 1).2)
    (fun r hr => E r hr 0 (Nat.zero_lt_succ 1)) (fun r hr => E r hr 1 (Nat.lt_succ_self 1))
    hon.2.2.2.1 hj hpc hsk hall hw hcov hrd hpcT hin

theorem cfQ_eqvR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat)
    (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s h K T : Nat) (hTK : T <= K) (hW : 1 <= 2 * h)
    (hsz : mw + b <= pw 2 s) (hb : 1 <= pw 2 s)
    (P1 P2 Ps : Nat -> List Bool) (Wps : Nat -> List Bool) (ps psPd : List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (Q j : Nat) (c : Cfg) (d : V2) (J : Nat -> Bool) (n : Nat) (jf : Nat -> Nat)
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
    (hrd : forall u, u ∈ (prH (pw 2 s) K (skT mw xw p b (pw 2 s) c K) (j + 1)) -> Found.Pnp1742.ValRd K (tv xs k (2 * h) K Ps (Found.Pnp1502.pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) u).1 (Found.Pnp1255.valT mw xw p b (pw 2 s) c K u))
    (hpcT : Found.Pnp1502.pcTab xs k (2 * h) ps j = Found.Pnp1718.PCt mw xw p b c j)
    (hin : (St mw xw p b c (j + 1)).pc <= p.length) :
    EqvK T (Found.Pnp1607.cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J K Wps T n
        (fun i => jf i) c Q)
      (tops (pw 2 s) (St mw xw p b c (j + 1))) := by
  rw [Found.Pnp1607.cfQ_eq xs k h s K psK K Ps ps _ d J K Wps T n _ c Q j hj]
  exact item_eqvCR mw xw p b xs k psK s h K T hTK hW hsz hb P1 P2 Ps Wps ps psPd hl1 hl2 hv1 hv2 Q j c d J K
    (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) _ hc hTK m bb psO psG Q0 Q1 Cl Pg cf hon hj hcovW hfix hza
    hsk hall (Found.Pnp1492.hw_wOf (fun i => jf i + 1) _ n) hcov hrd hpcT hin

end Found.Pnp1888

#print axioms Found.Pnp1888.item_eqvTR
#print axioms Found.Pnp1888.item_eqvCR
#print axioms Found.Pnp1888.cfQ_eqvR
