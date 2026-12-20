/-
  T330 piece 2019. found/Pnp2019 -- pad_allRunB: pad_allRun (Pnp1607) with the
  universal claim check hall asked only at nodes j <= B and the item block nodes at most B + 1
  (route (a)-2, concrete checker H10 step (iv), rebuild on the bounded claim check that the y copy
  gives, hallB_of_Y, Pnp2002).

  cfQ_eq, pad_allRunB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1607
import found.Pnp2018

namespace Found.Pnp2019

set_option autoImplicit false


open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD)
open Found.Pnp1437 (itemP)
open Found.Pnp1466 (wOf)
open Found.Pnp1471 (Cof)
open Found.Pnp1472 (vR)
open Found.Pnp1479 (tv)
open Found.Pnp743 (rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadV)

open Found.Pnp1304 (mnL)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1528 (cI)
open Found.Pnp1492 (hw_wOf pad_all)
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV)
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
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV)
open Found.Pnp1588 (coB)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)


open Found.Pnp1595 (coO)

/-- The item configuration with predecessor values read at node v. -/
def cfV (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (kc : Nat) (Wps : Nat -> List Bool) (T n : Nat)
    (jf : Nat -> Nat) (c : Cfg) (Q v : Nat) : Cfg :=
  cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
      (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
        (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
        (prP kc (Cof xs k (2 * h) (2 * h) Wps) v)))
      (binV (fN xs k Q (2 * h) 0)))
    xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps

/-- The item configuration read at the item's own node field. -/
def cfQ (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (kc : Nat) (Wps : Nat -> List Bool) (T n : Nat)
    (jf : Nat -> Nat) (c : Cfg) (Q : Nat) : Cfg :=
  cfV xs k h s K psK kk Ps ps skT d J kc Wps T n jf c Q (binV (fN xs k Q (2 * h) 0))

theorem cfQ_eq (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat) (Ps : Nat -> List Bool)
    (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (kc : Nat) (Wps : Nat -> List Bool)
    (T n : Nat) (jf : Nat -> Nat) (c : Cfg) (Q j : Nat) (hj : binV (fN xs k Q (2 * h) 0) = j + 1) :
    cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c Q = cfV xs k h s K psK kk Ps ps skT d J kc Wps T n jf c Q (j + 1) := by
  show cfV xs k h s K psK kk Ps ps skT d J kc Wps T n jf c Q (binV (fN xs k Q (2 * h) 0)) = _
  rw [hj]

theorem pad_allRunB (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= kk) (hTK : T <= K) (hkT : kk <= T)
    (n : Nat) (Qf jf : Nat -> Nat) (hW : 1 <= 2 * h)
    (hinc : forall t, t + 1 < n -> jf t + 1 < jf (t + 1) + 1)
    (hlt : forall i, i < n -> forall u, u ∈ prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1) -> u < jf i + 1)
    (hj : forall i, i < n -> binV (fN xs k (Qf i) (2 * h) 0) = jf i + 1) (B : Nat) (hjB : forall i, i < n -> jf i <= B)
    (hcov : forall i, i < n -> CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J
      (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n) (jf i + 1))
    (hall : forall j r e w', j <= B -> r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall i, i < n -> forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k (Qf i) (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = [])
    (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (psPd : List Bool)
    (H : forall i, i < n ->
      allA xs k s (2 * h) (fN xs k (Qf i) (2 * h) 0) (itemP (Qf i) (2 * h))
        (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true /\
      mnL (irunW m xs Pg b (cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i))).pc Pg.length =
        binV (rdL xs k (binV (rA ps (fN xs k (Qf i) (2 * h) 0))) (2 * h) []) /\
      binV (fN xs k (Qf i) (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []) + 1 /\
      (rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []).length = 2 * h /\
      (cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i)).pc =
        binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []))) (2 * h) []) /\
      (cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i)).pc <= Pg.length /\
      (forall r, r < T -> okOC xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h)
        (Wps (2 * r + 0)) (Ps r) (fN xs k (Qf i) (2 * h) 0)
        ((irunW m xs Pg b (cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i))).regs r) = true) /\
      forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) psK P1
        (fun r => Wps (2 * r + 0)) (fN xs k (Qf i) (2 * h) 0) r = true) :
    forall i, i < n ->
      PadV (vR d (prP kc (Cof xs k (2 * h) (2 * h) Wps))
          (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))))
          J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT) (fun i => jf i + 1) i).1
        (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)).1 := by
  have E : forall i, i < n -> cfQ xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i) = (cfV xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i) (jf i + 1)) :=
    fun i hi => cfQ_eq xs k h s K psK kk Ps ps skT d J kc Wps T n jf c (Qf i) (jf i) (hj i hi)
  refine Found.Pnp2018.pad_allCoB xs k h s K psK kk Ps ps skT d J kc Wps T hTc hTn hTK hkT n Qf jf hW hinc hlt hj B hjB hcov
    hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc (fun i hi => (H i hi).1) m b Pg (fun i hi r hr => ?_)
    (Found.Pnp1606.hco_items xs k s h T n Qf psK P1 Wps (fun i hi => (H i hi).2.2.2.2.2.2.2))
    hP (fun i => rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []) (fun i hi => ?_)
    (fun i hi => (H i hi).2.2.1) (fun i hi => (H i hi).2.2.2.1) (fun i hi => (H i hi).2.2.2.2.1)
    (fun i hi => (H i hi).2.2.2.2.2.1)
  · have t := (H i hi).2.2.2.2.2.2.1 r (Nat.lt_of_lt_of_le hr hkT)
    rw [E i hi] at t
    exact t
  · have t := (H i hi).2.1
    rw [E i hi] at t
    exact t

end Found.Pnp2019

#print axioms Found.Pnp2019.cfQ_eq
#print axioms Found.Pnp2019.pad_allRunB
