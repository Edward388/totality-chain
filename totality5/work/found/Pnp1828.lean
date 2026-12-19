/-
  T330 piece 1828. found/Pnp1828 -- an honest item in the soundness step, with slot pointers given by
  values (route (a)-2, PNP_MAP note 91 progress 485, completeness step H9d1e25-4b): hr_tab (Pnp1823) and
  honI_tab (Pnp1826) with the honest slot constants bin Lp (i B + ...) replaced by the pointers the
  checker of the soundness step has (K0 = psK, P1, P2 as long as psK with val P1 = val psK + s and
  val P2 = val psK + s + W; Pnp1528), through slot_cellsV (Pnp1827): hr_tabV builds the record
  hypothesis HR of honI_item3 (Pnp1712) and honI_tabV gives the honest cell condition HonI.

  hr_tabV, honI_tabV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1826
import found.Pnp1827

namespace Found.Pnp1828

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

theorem hr_tabV (xs : List (List Bool)) (k s V T K Q : Nat)
    (C0 C1 Ps K0 P1 P2 Hh psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat) (recs : List (List Bool))
    (hkey : fN xs k Q (V + 1) 0 = bitsW (V + 1) w) (hwW : w < pw 2 (V + 1))
    (hTK : forall i, i < T -> i < K) (hK0 : forall i, K0 i = psK i)
    (hn1 : forall i, (P1 i).length = (psK i).length) (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s) (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + (V + 1)))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) w =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K w)
    (hC0 : forall i, C0 i = psC (2 * i + 0)) (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) w))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) w))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw p b (pw 2 s) c i (segI (pw 2 s) (beta mw xw p b (pw 2 s) c i w))) w
        (Cof xs k (V + 1) (V + 1) psC w i 0).1 (Cof xs k (V + 1) (V + 1) psC w i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw p b (pw 2 s) c i (segI (pw 2 s) (beta mw xw p b (pw 2 s) c i w) + 1)) w
        (Cof xs k (V + 1) (V + 1) psC w i 1).1 (Cof xs k (V + 1) (V + 1) psC w i 1).2 w')
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j))
    (hrec : forall i, i < T ->
      RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w))
        (fun j => nthL recs (8 * i + j)))
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true) :
    forall i, i < T ->
      rdL xs k (binV (rA (C0 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = clmB V (cl0 mw xw p b (pw 2 s) c w i) /\
      rdL xs k (binV (rA (C1 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = clmB V (cl1 mw xw p b (pw 2 s) c w i) /\
      fixC (clmB V (cl0 mw xw p b (pw 2 s) c w i)) = some (sdec V (cl0 mw xw p b (pw 2 s) c w i)) /\
      fixC (clmB V (cl1 mw xw p b (pw 2 s) c w i)) = some (sdec V (cl1 mw xw p b (pw 2 s) c w i)) /\
      rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [] =
        rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [] /\
      rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [] =
        rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [] /\
      rdL xs k (binV (rA (P1 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (K0 i) (fN xs k Q (V + 1) 0))) s [] = skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (P2 i) (fN xs k Q (V + 1) 0))) (V + 1) [] =
        bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w) /\
      (forall j, j < 8 -> fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) /\
      RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w))
        (fun j => nthL recs (8 * i + j)) /\
      okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true := by
  intro i hi
  have hlw : binV (bitsW (V + 1) w) = w := Found.Pnp1385.binV_bitsW (V + 1) w hwW
  have sc := Found.Pnp1827.slot_cellsV xs k psK P1 P2 s (V + 1) K mw xw p b c w i (bitsW (V + 1) w) (hTK i hi)
    (hn1 i) (hn2 i) (hv1 i) (hv2 i) hlw h1 (hB i w) hH
  refine ⟨?_, ?_, Found.Pnp1709.fixC_sdec V _, Found.Pnp1709.fixC_sdec V _, rfl, rfl, ?_, ?_, ?_,
    hfld i hi, hrec i hi, hok i hi⟩
  · rw [hkey, hC0]
    exact Found.Pnp1816.clm_cell xs k (V + 1) V psC w i 0 _ w (hf0 i hi) (hl0 i hi)
  · rw [hkey, hC1]
    exact Found.Pnp1816.clm_cell xs k (V + 1) V psC w i 1 _ w (hf1 i hi) (hl1 i hi)
  · rw [hkey]; exact sc.2.1
  · rw [hkey, hK0]; exact sc.1
  · rw [hkey]; exact sc.2.2

theorem honI_tabV (xs : List (List Bool)) (k s V T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) (u : Nat) (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW (V + 1) (u + 1)))) (V + 1) [] = bitsW (V + 1) u)
    (hpc : rdL xs k (binV (rA ps (bitsW (V + 1) u))) (V + 1) [] = fN xs k (Q + 1 * (V + 1)) (V + 1) 0)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (K : Nat) (psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (bw : Nat) (cw : Cfg) (recs : List (List Bool))
    (hTK : forall i, i < T -> i < K) (hK0 : forall i, K0 i = psK i)
    (hn1 : forall i, (P1 i).length = (psK i).length) (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s) (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hsk : forall m, m <= u + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) m =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K m)
    (hC0 : forall i, C0 i = psC (2 * i + 0)) (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hall : forall r e w', r < T -> e < 2 ->
      LCk (Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1))) r e (u + 1))
        (u + 1) (Cof xs k (V + 1) (V + 1) psC (u + 1) r e).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) r e).2 w')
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
    (hr_tabV xs k s V T K Q C0 C1 Ps K0 P1 P2 Hh psK psC mw xw pg bw cw (u + 1) recs hj hu
      hTK hK0 hn1 hn2 hv1 hv2 h1 hB (hsk (u + 1) (Nat.le_refl _)) hC0 hC1 hf0 hf1
      (fun i hi => Found.Pnp1825.lck_true mw xw pg bw (pw 2 s) cw K i 0 (u + 1) (hTK i hi) _
        (hsk (u + 1) (Nat.le_refl _)) (fun m hm => hsk m (Nat.le_of_lt hm)) _ _ (fun w' => hall i 0 w' hi (Nat.zero_lt_succ 1)))
      (fun i hi => Found.Pnp1825.lck_true mw xw pg bw (pw 2 s) cw K i 1 (u + 1) (hTK i hi) _
        (hsk (u + 1) (Nat.le_refl _)) (fun m hm => hsk m (Nat.le_of_lt hm)) _ _ (fun w' => hall i 1 w' hi (Nat.lt_succ_self 1)))
      hfld hrec hok)
    oo ff HO

end Found.Pnp1828

#print axioms Found.Pnp1828.hr_tabV
#print axioms Found.Pnp1828.honI_tabV
