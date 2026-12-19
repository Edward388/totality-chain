/-
  T330 piece 1831. found/Pnp1831 -- an honest item in the soundness step from the table facts, up to the
  item fields (route (a)-2, PNP_MAP note 91 progress 488, completeness step H9d1e25-5c): honI_tabV
  (Pnp1828) with its record hypothesis hrec supplied by hr_recsV (Pnp1830) at the own node u + 1 (the
  high chunk slot Hh is P1, as in the checker's record answer allA ... psK P1 P2 P1; Pnp1528). The
  record list exists (8 T cells of width V + 1), and an item whose record fields are that list meets
  the honest cell condition HonI (honI_ex). The soundness proof is for every z, so it takes z to be the
  string whose item fields are these lists.

  honI_ex.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1828
import found.Pnp1830

namespace Found.Pnp1831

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

theorem honI_ex (xs : List (List Bool)) (k s V T m b : Nat) (ps psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) (u : Nat) (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW (V + 1) (u + 1)))) (V + 1) [] = bitsW (V + 1) u)
    (hpc : rdL xs k (binV (rA ps (bitsW (V + 1) u))) (V + 1) [] = fN xs k (Q + 1 * (V + 1)) (V + 1) 0)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (K : Nat) (psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (pg : List IIns) (bw : Nat) (cw : Cfg)
    (hTK : forall i, i < T -> i < K) (hK0 : forall i, K0 i = psK i) (hHh : forall i, Hh i = P1 i)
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
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (hb : bw <= pw 2 s) (hW : s + 2 <= V + 1) (hS : pw 2 s < pw 2 (V + 1)) (hwV : u + 1 < pw 2 V)
    (hL : forall i, i < T -> binV (bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length -
      beta mw xw pg bw (pw 2 s) cw i (u + 1))) <= pw 2 s)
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
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ Found.Pnp1653.AllW (V + 1) recs /\
      ((forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) ->
      HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c) := by
  obtain ⟨recs, hlen, hAW, hrec⟩ := Found.Pnp1830.hr_recsV xs k psK P1 P2 s (V + 1) K V T mw xw pg bw cw (u + 1)
    (fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i (u + 1)))
    hb h1 hW hS hB hL hTK hn1 hn2 hv1 hv2 hwV hsk
  exact ⟨recs, hlen, hAW, fun hfld => Found.Pnp1828.honI_tabV xs k s V T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c u hu hj hd hpc hle hE K psK psC mw xw pg bw cw recs hTK hK0 hn1 hn2 hv1 hv2 h1 hB hsk hC0 hC1 hf0 hf1 hall hfld (fun i hi => by rw [hHh i]; exact hrec i hi) hok oo ff HO⟩

end Found.Pnp1831

#print axioms Found.Pnp1831.honI_ex
