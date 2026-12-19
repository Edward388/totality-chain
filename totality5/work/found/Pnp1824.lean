/-
  T330 piece 1824. found/Pnp1824 -- an honest item from cell facts with the record hypothesis built
  (route (a)-2, PNP_MAP note 91 progress 481, completeness step H9d1e25-1): honI_item3 (Pnp1712) with
  item width V + 1 and its record hypothesis HR supplied by hr_tab (Pnp1823) at the own node u + 1 of
  the item (the own key fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1) is the hypothesis hj). The claim
  values, decodings, high chunks, skeleton readings and record fields of HR are the honest ones of the
  node layout (cl0, cl1, sdec, skHi, skLo, window length), so what is left are the cell facts of the
  claim check (optB, LCk, okRC), the skeleton facts of the table and the record list facts (honI_hr).

  honI_hr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1823

namespace Found.Pnp1824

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
open Found.Pnp1359 (okRC lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1346 (okCP)
open Found.Pnp1318 (dropC)
open Found.Pnp1317 (encC)
open Found.Pnp1237 (irunW)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1709 (sdec)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)

theorem honI_hr (xs : List (List Bool)) (k s V T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) (u : Nat) (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW (V + 1) (u + 1)))) (V + 1) [] = bitsW (V + 1) u)
    (hpc : rdL xs k (binV (rA ps (bitsW (V + 1) u))) (V + 1) [] = fN xs k (Q + 1 * (V + 1)) (V + 1) 0)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (K Lp B : Nat) (psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (bw : Nat) (cw : Cfg) (recs : List (List Bool))
    (hTK : forall i, i < T -> i < K) (hK : forall i, psK i = bin Lp (i * B))
    (hK0 : forall i, K0 i = bin Lp (i * B)) (hP1 : forall i, P1 i = bin Lp (i * B + s))
    (hP2 : forall i, P2 i = bin Lp (i * B + s + (V + 1)))
    (hfit : forall i, i < T -> i * B + s + (V + 1) < p2 Lp)
    (h1 : 1 <= pw 2 s) (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) (u + 1) =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K (u + 1))
    (hC0 : forall i, C0 i = psC (2 * i + 0)) (hC1 : forall i, C1 i = psC (2 * i + 1))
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
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length -
          beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (fun j => nthL recs (8 * i + j)))
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (oo ff : Nat -> List Bool)
    (HO : forall r, r < T ->
      rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] = oo r /\
      rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r /\
      binV (ff r) = binV (rdL xs k (binV (rA (Q0 r) (fN xs k Q (V + 1) 0))) s []) /\
      ((Exists fun v => rdL xs k (binV (rA (Cl r) (fN xs k Q (V + 1) 0))) (V + 1) [] = false :: v) \/
        Exists fun L => rdL xs k (binV (rA (Cl r) (fN xs k Q (V + 1) 0))) (V + 1) [] = true :: L /\
          binV (oo r) + pw 2 s * binV (rdL xs k (binV (rA (Q1 r) L)) (V + 1) []) =
            pw 2 s * binV (rdL xs k (binV (rA (Q1 r) (fN xs k Q (V + 1) 0))) (V + 1) [])) /\
      Exists fun u0 : List Bool => Exists fun l0 : List (Option Bool) => Exists fun lo : List (Option Bool) =>
        fixC (rdL xs k (binV (rA (psO r) (fN xs k Q (V + 1) 0))) (V + 1) []) = some u0 /\
        lstC xs k (V + 1) (psO r) (psG r) (fN xs k Q (V + 1) 0) = encC l0 /\
        ownO xs k (V + 1) (psG r) (fN xs k Q (V + 1) 0) = encC lo /\
        okCP (binV (ff r)) (dropC (binV (oo r)) l0) lo ((irunW m xs Pg b c).regs r) = true) :
    HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c :=
  Found.Pnp1712.honI_item3 xs k s (V + 1) T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c u hu
    hj hd hpc hle hE recs
    (fun i => clmB V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i))
    (fun i => clmB V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
    (fun i => sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i))
    (fun i => sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
    (fun i => rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
    (fun i => rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
    (fun i => skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
    (fun i => skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
    (fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length -
      beta mw xw pg bw (pw 2 s) cw i (u + 1)))
    (Found.Pnp1823.hr_tab xs k s V T K Lp B Q C0 C1 Ps K0 P1 P2 Hh psK psC mw xw pg bw cw (u + 1) recs hj hu
      hTK hK hK0 hP1 hP2 hfit h1 hB hH hC0 hC1 hf0 hf1 hl0 hl1 hfld hrec hok)
    oo ff HO

end Found.Pnp1824

#print axioms Found.Pnp1824.honI_hr
