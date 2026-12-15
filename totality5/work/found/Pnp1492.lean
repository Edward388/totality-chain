/-
  T330 piece 1492. found/Pnp1492 -- all listed items: the witness table values agree with the
  recursive values up to padding (route (a)-2, PNP_MAP note 91 progress 119): take n items, item i
  at position Qf i with block field of node blk i = jf i + 1, the witness value list
  w = wOf blk (tv o blk) n (Pnp1479: the table value of a node) and g = tv. Every entry of w carries
  the table value of its node (hw_wOf). With the checks of each item (records accepted, cover of
  its block, the universal claim check, readouts) Pnp1491.item_hWC gives the hypothesis hW of
  Pnp1476.pad_ind item by item; with increasing blocks and predecessors below their block, pad_all
  concludes that the table value of every item agrees with the recursive value vR up to padding.

  hw_wOf, pad_all.
    * hw_wOf, pad_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1491
import found.Pnp1476
import found.Pnp1470

namespace Found.Pnp1492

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

/-- Every entry of the witness list wOf blk (t o blk) n carries the value t of its node. -/
theorem hw_wOf {α : Type} (blk : Nat -> Nat) (t : Nat -> α) (n : Nat) :
    forall e, e ∈ wOf blk (fun i => t (blk i)) n -> e.2 = t e.1 := by
  intro e he
  obtain ⟨i, _, ei⟩ := Found.Pnp1470.mem_wOf blk (fun i => t (blk i)) e n he
  rw [ei]

/-- All n listed items: the table values agree with the recursive values up to padding. -/
theorem pad_all (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
    (Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= kk) (hTK : T <= K)
    (n : Nat) (Qf jf : Nat -> Nat) (hW : 1 <= 2 * h)
    (hinc : forall t, t + 1 < n -> jf t + 1 < jf (t + 1) + 1)
    (hlt : forall i, i < n -> forall u, u ∈ prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1) -> u < jf i + 1)
    (hj : forall i, i < n -> binV (fN xs k (Qf i) (2 * h) 0) = jf i + 1)
    (hcov : forall i, i < n -> CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J
      (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) n) (jf i + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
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
    (hacc : forall i, i < n -> allA xs k s (2 * h) (fN xs k (Qf i) (2 * h) 0) (itemP (Qf i) (2 * h))
      (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat) (Pg : List IIns) (psO : Nat -> List Bool)
    (hokD : forall i, i < n -> forall r, r < kk ->
      okOC xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r)
        (fN xs k (Qf i) (2 * h) 0)
        ((irunW m xs Pg b (cfgD (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
            (mapFst (look (vw d J (tv xs k (2 * h) kk Ps pcT skT)
              (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) n))
              (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
            (binV (fN xs k (Qf i) (2 * h) 0)))
          xs k (itemP (Qf i) (2 * h)) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps
          (fN xs k (Qf i) (2 * h) 0))).regs r) = true)
    (hlo : forall i, i < n -> forall r, r < kk ->
      segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1 * pw 2 s +
        binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
      (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1)
    (hsrc : forall i, i < n -> forall r, r < kk ->
      forall e, e < binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (mapFst (look (vw d J (tv xs k (2 * h) kk Ps pcT skT)
            (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) n))
            (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
          (binV (fN xs k (Qf i) (2 * h) 0)) r
          (segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k (Qf i) (2 * h) 0)))
          (binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
    (hpc : forall i, i < n -> (irunW m xs Pg b (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (mapFst (look (vw d J (tv xs k (2 * h) kk Ps pcT skT)
          (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) n))
          (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
        (jf i + 1))).pc = pcT (jf i + 1)) :
    forall i, i < n ->
      PadV (vR d (prP kc (Cof xs k (2 * h) (2 * h) Wps))
          (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))))
          J (tv xs k (2 * h) kk Ps pcT skT) (fun i => jf i + 1) i).1
        (tv xs k (2 * h) kk Ps pcT skT (jf i + 1)).1 :=
  Found.Pnp1476.pad_ind m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))) d
    (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J (tv xs k (2 * h) kk Ps pcT skT) (fun i => jf i + 1) n
    (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) hinc hlt
    (fun i hi => Found.Pnp1491.item_hWC xs k h s K psK kk Ps pcT skT d J
      (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps pcT skT (jf i + 1)) n)
      (hw_wOf (fun i => jf i + 1) (tv xs k (2 * h) kk Ps pcT skT) n)
      kc Wps T hTc hTn hTK (Qf i) (jf i) (hj i hi) hW (hcov i hi) hall (hfix i hi) hza P1 P2 hl1 hl2 hv1 hv2 c hc
      (hacc i hi) m b Pg psO kk (hokD i hi) (hlo i hi) (hsrc i hi) (hpc i hi))

end Found.Pnp1492

#print axioms Found.Pnp1492.hw_wOf
#print axioms Found.Pnp1492.pad_all
