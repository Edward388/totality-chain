/-
  T330 piece 1893. found/Pnp1893 -- the checker's start of a cone item is the true start (route (a)-2,
  PNP_MAP note 91 progress 556, completeness step H9d1e25-9i): cfQ_eqvR (Pnp1888) for the item of index
  i of the cone of goal block jt, at width 2 (h + 1) and the run on the witness-free list xs0. Its
  table and cover hypotheses come from the table facts TFH (Pnp1877) of the nodes up to the item's node
  and from the cone: the node field gives the node (binV_bitsW), the claim cells are fixed and the pc
  cell is the true pc (fix_tfh, pc_tfh, Pnp1890), the table values read like the true values (the
  second half of RdV), the claimed and true predecessors lie inside pr (prP_sub, prH_sub, Pnp1891), and
  the cone items cover them (cov_jf, covH_jf, Pnp1892). This is the hypothesis zhe of chk_honC
  (Pnp1763) for one item (zhe_item).

  zhe_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1888
import found.Pnp1890
import found.Pnp1891
import found.Pnp1892

namespace Found.Pnp1893
open Found.Pnp1281 (coneL)
open Found.Pnp1726 (nthN)
open Found.Pnp1731 (predL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1179 (pw)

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

theorem zhe_item (m : Nat)
    (xs0 : List (List Bool))
    (Pg : List IIns)
    (b : Nat)
    (xs : List (List Bool))
    (k : Nat)
    (psK : Nat -> List Bool)
    (s h K T : Nat)
    (hTK : T <= K)
    (hW : 1 <= 2 * (h + 1))
    (hsz : m + b <= pw 2 s)
    (hb : 1 <= pw 2 s)
    (P1 P2 Ps : Nat -> List Bool)
    (Wps : Nat -> List Bool)
    (ps psPd : List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length)
    (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * (h + 1))
    (Q : Nat)
    (c : Cfg)
    (d : V2)
    (J : Nat -> Bool)
    (pr : Nat -> List Nat) (jt : Nat) (hpr : forall j i, i ∈ pr j -> i < j) (hjt : J jt = false) (h0 : J 0 = true)
    (i : Nat) (hi : i < (predL (coneL pr J jt)).length)
    (jf : Nat -> Nat)
    (hc : forall r, r < T -> c.regs r = [])
    (psO psG Q0 Q1 Cl : Nat -> List Bool)
    (cf : Cfg)
    (hon : HonI xs k s (2 * (h + 1)) T m b ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1
      psO psG Q0 Q1 Cl Pg Q cf)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * (h + 1)) []) = true)
    (hsk : forall u, u <= (nthN (predL (coneL pr J jt)) i) + 1 -> skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) u = skT m xs0 Pg b (pw 2 s) c K u)
    (hall : forall j r e w', r < K -> e < 2 ->
      Found.Pnp1286.LCk (Found.Pnp1287.tp (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hq : fN xs k Q (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) ((nthN (predL (coneL pr J jt)) i) + 1)) (hlt : (nthN (predL (coneL pr J jt)) i) + 1 < pw 2 (2 * (h + 1)))
    (hjf : forall i, i < (predL (coneL pr J jt)).length -> jf i = nthN (predL (coneL pr J jt)) i)
    (hp1 : (nthN (predL (coneL pr J jt)) i) ∈ pr ((nthN (predL (coneL pr J jt)) i) + 1))
    (hCl : forall dd, dd < 2 * K -> Exists fun bb => Exists fun uu => rdL xs k (binV (rA (Wps dd) (bitsW (2 * (h + 1)) ((nthN (predL (coneL pr J jt)) i) + 1)))) (2 * (h + 1)) [] = bb :: uu /\ (bb = true -> binV uu ∈ pr ((nthN (predL (coneL pr J jt)) i) + 1)))
    (hT : forall v, v <= (nthN (predL (coneL pr J jt)) i) + 1 -> Found.Pnp1877.TFH xs xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) v)
    (hP : Found.Pnp1516.ClosedP Pg) (hcw : c.pc <= Pg.length) :
    EqvK T (Found.Pnp1607.cfQ xs k (h + 1) s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J K Wps T (predL (coneL pr J jt)).length
        (fun i => jf i) c Q)
      (tops (pw 2 s) (St m xs0 Pg b c ((nthN (predL (coneL pr J jt)) i) + 1))) := by
  have hv : (nthN (predL (coneL pr J jt)) i) + 1 ∈ (coneL pr J jt) := by
    rw [(Found.Pnp1732.nth_cone pr J jt hpr hjt h0 i hi).1]
    exact Found.Pnp1732.nth_mem (coneL pr J jt) i (Found.Pnp1732.nth_cone pr J jt hpr hjt h0 i hi).2
  have hj : binV (fN xs k Q (2 * (h + 1)) 0) = (nthN (predL (coneL pr J jt)) i) + 1 := by rw [hq]; exact Found.Pnp1385.binV_bitsW (2 * (h + 1)) _ hlt
  have hsubP := Found.Pnp1891.prP_sub xs k (2 * (h + 1)) K Wps pr (nthN (predL (coneL pr J jt)) i) hp1 hCl
  have hsubH := Found.Pnp1891.prH_sub xs k (2 * (h + 1)) K s Wps pr (nthN (predL (coneL pr J jt)) i) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K) hall hsk hp1 hCl
  have hfix := Found.Pnp1890.fix_tfh xs xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg _ ((nthN (predL (coneL pr J jt)) i) + 1) Q
    (hT _ (Nat.le_refl _)) (Nat.succ_le_succ (Nat.zero_le _)) hq
  have hpc := Found.Pnp1890.pc_tfh xs xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg _ (nthN (predL (coneL pr J jt)) i) (hT _ (Nat.le_succ _)) hP hcw
  have hpcT := hpc.1
  have hin := hpc.2
  have hrd : forall u, u ∈ (Found.Pnp741.prH (pw 2 s) K (Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K) ((nthN (predL (coneL pr J jt)) i) + 1)) ->
      Found.Pnp1742.ValRd K (Found.Pnp1479.tv xs k (2 * (h + 1)) K Ps (Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps) (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) u).1
        (Found.Pnp1255.valT m xs0 Pg b (pw 2 s) c K u) :=
    fun u hu => (hT u (Nat.le_of_lt (hpr _ u (hsubH u hu)))).1.2
  exact Found.Pnp1888.cfQ_eqvR m xs0 Pg b xs k psK s (h + 1) K T hTK hW hsz hb P1 P2 Ps Wps ps psPd hl1 hl2 hv1 hv2 Q (nthN (predL (coneL pr J jt)) i) c d J (predL (coneL pr J jt)).length jf hc m b psO psG Q0 Q1 Cl Pg cf hon hj (Found.Pnp1892.cov_jf pr J jt hpr hjt h0 jf _ hjf _ ((nthN (predL (coneL pr J jt)) i) + 1) hv hsubP) hfix hza hsk hall (Found.Pnp1892.covH_jf pr J jt hpr hjt h0 jf _ hjf _ ((nthN (predL (coneL pr J jt)) i) + 1) hv hsubH) hrd hpcT hin

end Found.Pnp1893

#print axioms Found.Pnp1893.zhe_item
