/-
  T330 piece 1844. found/Pnp1844 -- the block output equation of the cone items (route (a)-2, PNP_MAP
  note 91 progress 501, completeness step H9d1e25-7i): when the simulated program is the checker's
  program (machine m, input xs, program Pg, block length b), the registers after block u + 1 are the
  block run from the top window of the configuration after block u followed by the kept bottom part
  (st_succ, block_runS; ro_eq), so the block output hypothesis of honI_coneB (Pnp1843) is discharged
  by the window bound m + b <= 2^s (honI_coneS).

  ro_eq, honI_coneS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1843
import found.Pnp1240

namespace Found.Pnp1844

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (itemL)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0)
open Found.Pnp1709 (cn)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp1713 (kk)
open Found.Pnp1237 (irunW)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1359 (okRC)
open Found.Pnp1709 (sdec)
open Found.Pnp1705 (cl1)

theorem ro_eq (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (bw s : Nat) (cw : Cfg) (hsz : mw + bw <= pw 2 s)
    (u r : Nat) :
    (Found.Pnp1244.St mw xw pg bw cw (u + 1 + 1)).regs r =
      (irunW mw xw pg bw (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (u + 1)))).regs r ++
        Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs r) := by
  rw [Found.Pnp1244.st_succ mw xw pg bw cw (u + 1)]
  exact (Found.Pnp1240.block_runS mw xw pg bw (pw 2 s) hsz (Found.Pnp1244.St mw xw pg bw cw (u + 1))).2 r

theorem honI_coneS (xs : List (List Bool))
    (k s V T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0 = bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : forall ix, ix < L.length -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk (Found.Pnp1726.nthN L ix))
      (Found.Pnp1261.v2 m xs Pg b (pw 2 s) cw K (Found.Pnp1726.nthN L ix)))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs Pg b (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hsk : forall ix, ix < L.length -> forall v, v <= (Found.Pnp1726.nthN L ix) + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT m xs Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : b <= pw 2 s)
    (ff : Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (F : Nat -> Nat -> Nat -> List Bool)
    (hG : forall ix, ix < L.length -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1)
      (binV ((F ix) r 1)) (binV ((F ix) r 0)))
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (F ix) r 0 = bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (hsz : m + b <= pw 2 s)
    (hW : s + 2 <= V + 1)
    (hS : pw 2 s < pw 2 (V + 1))
    (hL : forall ix, ix < L.length -> forall i, i < T -> binV (bitsW (V + 1) (((Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length -
      beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) <= pw 2 s) :
    forall ix, ix < L.length ->    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ Found.Pnp1653.AllW (V + 1) recs /\
      ((forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) ->
      HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))) :=
  Found.Pnp1843.honI_coneB xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC m xs Pg b cw m b ps psPd Pg hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hN hb ff h0f h1f hff F hG hfk hkk (fun ix _ r _ => ro_eq m xs Pg b s _ hsz (Found.Pnp1726.nthN L ix) r) hW hS hL

end Found.Pnp1844

#print axioms Found.Pnp1844.ro_eq
#print axioms Found.Pnp1844.honI_coneS
