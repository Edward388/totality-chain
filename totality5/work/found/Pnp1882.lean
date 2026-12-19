/-
  T330 piece 1882. found/Pnp1882 -- the table fact of the goal node from its goal check (route (a)-2,
  PNP_MAP note 91 progress 545, completeness step H9d1e25-8x): the goal check of block j + 1 on its
  witness string gives every conjunct of the table fact TFH (j + 1) (Pnp1877): the table value agrees
  with the true value up to reads (goal_rdv, Pnp1871, moved to the witness-free list xs0 by v2_eq,
  Pnp1879), the predecessor cell holds j (pd_goal, Pnp1872), the claim cells decode and okRC passes
  (clm_goal, Pnp1874), the last-contact checks hold for the true run (lck_node, Pnp1873), the honest
  keys are below 2^W, and the honest key table fact TabH holds (tabH_goal, Pnp1839). The run of the
  simulated program reads only strings that agree on the two lists (RdK, Pnp1860), so the facts of
  goal_rdv about the run on the witness string are those about the run on xs0 (tf_goal).

  tf_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1871
import found.Pnp1872
import found.Pnp1873
import found.Pnp1874
import found.Pnp1881
import found.Pnp1839

namespace Found.Pnp1882

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp752 (V2)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP prC tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD eqv_D blk_sound)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1528 (cI)
open Found.Pnp1498 (okOS out_F2S out_padS)
open Found.Pnp1362 (oC)
open Found.Pnp1339 (fldA)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp743 (rdC gLL)
open Found.Pnp731 (nthC)
open Found.Pnp1338 (decC)
open Found.Pnp1359 (lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp750 (skN)
open Found.Pnp690 (look)
open Found.Pnp1279 (vw)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadO)
open Found.Pnp1479 (tvF)
open Found.Pnp1495 (gLL_eq)
open Found.Pnp746 (winCfg)
open Found.Pnp1543 (SkEq)
open Found.Pnp1289 (rdL)
open Found.Pnp779 (onesL)
open Found.Pnp1353 (eqB)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1549 (accPc)

theorem tf_goal (xs : List (List Bool))
    (xs0 : List (List Bool)) (psPd : List Bool)
    (k h s K : Nat)
    (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool)
    (ps : List Bool)
    (d : V2)
    (J : Nat -> Bool)
    (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) e.1)
    (Wps : Nat -> List Bool)
    (T : Nat)
    (hTc : T <= K)
    (hTn : T <= K)
    (hTK : T <= K)
    (Q j : Nat)
    (hj : binV (fN xs k Q (2 * (h + 1)) 0) = j + 1)
    (hW : 1 <= 2 * (h + 1))
    (hcov : CovW (prP K (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps)) J w (j + 1))
    (hall : forall j r e w', r < K -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * (h + 1)) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length)
    (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * (h + 1))
    (c : Cfg)
    (hc : forall r, r < T -> c.regs r = [])
    (hacc : allA xs k s (2 * (h + 1)) (fN xs k Q (2 * (h + 1)) 0) (itemP Q (2 * (h + 1))) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat)
    (Pg : List IIns)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hP : ClosedP Pg)
    (dB : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * (h + 1)) 0)))
        xs k Q (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []))
    (hd : binV (fN xs k Q (2 * (h + 1)) 0) = binV dB + 1)
    (hdl : dB.length = 2 * (h + 1))
    (hst : binV (fN xs k (Q + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * (h + 1)) []))
    (hle : binV (fN xs k (Q + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) (2 * (h + 1)) (psO r) (Ps r) (fN xs k Q (2 * (h + 1)) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * (h + 1)) 0)))
        xs k Q (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * (h + 1)) (psO r) (Ps r) (fN xs k Q (2 * (h + 1)) 0))) (binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * (h + 1)) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * (h + 1)) 0))
    (hsz' : m + b <= pw 2 s)
    (hb1 : 1 <= pw 2 s)
    (hokP : Found.Pnp1256.ProgOK m xs Pg K)
    (hHt0 : forall u, u <= j + 1 -> (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) u = Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K u)
    (hTt0 : forall u, u < j + 1 -> Found.Pnp1786.RdV K ((tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1))) u) (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) c K u))
    (hpd : binV (fN xs k Q (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) c r (j + 1) (binV (F r 1)) (binV (F r 0)))
    (hf0 : forall r, r < K -> F r 0 = bitsW (2 * (h + 1)) (Found.Pnp1713.kk m xs0 Pg b s c r (j + 1)))
    (hkv : forall r, r < K -> Found.Pnp1713.kk m xs0 Pg b s c r (j + 1) < pw 2 (2 * (h + 1))) :
    Found.Pnp1877.TFH xs xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) (j + 1) := by
  have hS : forall i, Found.Pnp1244.St m xs Pg b c i = Found.Pnp1244.St m xs0 Pg b c i :=
    fun i => Found.Pnp1860.st_congr m Pg b xs xs0 hrk c i
  have hHt : forall u, u <= j + 1 -> (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) u = Found.Pnp1254.skT m xs Pg b (pw 2 s) c K u :=
    fun u hu => (hHt0 u hu).trans (Found.Pnp1879.skT_eq m xs xs0 Pg b c hS (pw 2 s) K u).symm
  have hTt : forall u, u < j + 1 -> Found.Pnp1786.RdV K ((tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1))) u) (Found.Pnp1261.v2 m xs Pg b (pw 2 s) c K u) :=
    fun u hu => by rw [Found.Pnp1879.v2_eq m xs xs0 Pg b c hS]; exact hTt0 u hu
  have hr := Found.Pnp1871.goal_rdv xs k (h + 1) s K psK Ps ps d J w hw Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP dB hend hd hdl hst hle psO hokS hlo hsrc hE hsz' hb1 hokP hHt hTt
  unfold Found.Pnp1877.TFH
  refine ⟨by rw [<- Found.Pnp1879.v2_eq m xs xs0 Pg b c hS]; exact hr, fun _ => ?_⟩
  have hb := Found.Pnp1872.fN_bits xs k Q (2 * (h + 1)) (j + 1) hj
  obtain ⟨c0, c1, c2⟩ := Found.Pnp1874.clm_goal xs k s (2 * (h + 1)) Q (j + 1) T (itemP Q (2 * (h + 1))) Wps (fun r => Wps (2 * r + 0))
    (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 hj hfix hacc
  obtain ⟨l0, l1⟩ := Found.Pnp1873.lck_node m xs0 Pg b (pw 2 s) c K T K xs k (2 * (h + 1)) (2 * (h + 1)) Wps (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1) hTK hTK
    (fun r e w' => hall j r e w') hHt0
  have pd := Found.Pnp1872.pd_goal xs k Q (2 * (h + 1)) (j + 1) psPd hj hpd
  rw [hb] at hG
  have tH := Found.Pnp1839.tabH_goal xs k (2 * (h + 1)) K (fun r => Wps (2 * r + 0)) Ps (bitsW (2 * (h + 1)) (j + 1)) m xs0 Pg b s c (j + 1) F hG hf0 hkv
  exact ⟨pd, c0, c1, l0, l1, c2, fun r hr => hkv r (Nat.lt_of_lt_of_le hr hTK), tH⟩

end Found.Pnp1882

#print axioms Found.Pnp1882.tf_goal
