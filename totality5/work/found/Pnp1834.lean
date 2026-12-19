/-
  T330 piece 1834. found/Pnp1834 -- the honest cell condition of one item in the soundness step (route
  (a)-2, PNP_MAP note 91 progress 491, completeness step H9d1e25-6c): honI_of (Pnp1656) with the
  checker's families of the soundness step (K0 = Q0 = psK, P1 = Hh = Q1, Cl = C0; Pnp1528): its record
  answer from the table facts (allA_tab, Pnp1832), its pre-checks from the table facts and the honest
  readout fields (coRd_tab, Pnp1833); the predecessor, pc, end pc and readout facts stay hypotheses
  (pd_cell, pc_cell and item_ok of Pnp1812-1814 supply them) (honI_tabF).

  honI_tabF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1832
import found.Pnp1833
import found.Pnp1656

namespace Found.Pnp1834

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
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

theorem honI_tabF (xs : List (List Bool)) (k s V T K Q : Nat) (C0 C1 Ps P1 P2 psK psC psO psG : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (bw : Nat) (cw : Cfg) (u : Nat) (recs : List (List Bool))
    (m b : Nat) (ps psPd : List Bool) (Pg : List IIns) (c : Cfg)
    (hu : u + 1 < pw 2 (V + 1)) (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW (V + 1) (u + 1)))) (V + 1) [] = bitsW (V + 1) u)
    (hpc : rdL xs k (binV (rA ps (bitsW (V + 1) u))) (V + 1) [] = fN xs k (Q + 1 * (V + 1)) (V + 1) 0)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)) + 1)) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).2 w')
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j))
    (hrec : forall i, i < T ->
      RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)) (clmB V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (fun j => nthL recs (8 * i + j)))
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (hsk : forall v, v <= u + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hwV : u + 1 < pw 2 V) (hb : bw <= pw 2 s) (ff : Nat -> List Bool)
    (h0f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r (u + 1)))
    (hkv : forall r, r < T -> kk mw xw pg bw s cw r (u + 1) < pw 2 (V + 1))
    (h1f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r (u + 1))))
    (hokc : forall r, r < T -> Found.Pnp1361.okOC xs k (Found.Pnp1362.oC ((itemP Q (V + 1)) + 8 * (V + 1) * T) (V + 1) r)
      (V + 1) (V + 1) (psO r) (psG r) (fN xs k Q (V + 1) 0) ((irunW m xs Pg b c).regs r) = true) :
    HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 psO psG psK P1 C0 Pg Q c :=
  Found.Pnp1656.honI_of xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 psO psG psK P1 C0 Pg Q c u hu hj hd hpc hle
    (Found.Pnp1832.allA_tab xs k s V T K Q C0 C1 Ps psK P1 P2 P1 psK psC mw xw pg bw cw (u + 1) recs hj hu hTK
      (fun _ => rfl) hn1 hn2 hv1 hv2 h1 hB (hsk (u + 1) (Nat.le_refl _)) hC0 hC1 hf0 hf1 hl0 hl1 hfld hrec hok)
    hE
    (fun r hr => Found.Pnp1833.coRd_tab xs k s V T K Q C0 psK P1 P2 psC mw xw pg bw cw (u + 1) r (ff r) hj hu hwV
      (hTK r hr) (hn1 r) (hn2 r) (hv1 r) (hv2 r) h1 hb (fun x => hB r x) hsk (hC0 r) (hf0 r hr) (hl0 r hr)
      (h0f r hr) (hkv r hr) (h1f r hr) (hff r hr))
    hokc

end Found.Pnp1834

#print axioms Found.Pnp1834.honI_tabF
