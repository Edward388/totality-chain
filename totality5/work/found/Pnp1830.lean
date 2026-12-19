/-
  T330 piece 1830. found/Pnp1830 -- honest record fields read through the two claims, for slot pointers
  given by values (route (a)-2, PNP_MAP note 91 progress 487, completeness step H9d1e25-5b): hi_claim and
  hr_recs (Pnp1822) with the high chunk slot Hh = P1 a pointer related to the table key psK by length and
  value (val P1 = val psK + s, val P2 = val psK + s + W; Pnp1528) instead of the constant bin Lp (i B + s),
  through slot_cellsV (Pnp1827). hr_recsV gives the record list with RecOk in exactly the form of the
  hypothesis hrec of hr_tabV and honI_tabV (Pnp1828) with Hh = P1.

  hi_claimV, hr_recsV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1822
import found.Pnp1827

namespace Found.Pnp1830

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1709 (sdec cn)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)

theorem hi_claimV (xs : List (List Bool)) (k : Nat) (psK P1 P2 : Nat -> List Bool) (s W K V : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (i : Nat) (o : Option Nat)
    (hi : i < K)
    (hn1 : (P1 i).length = (psK i).length) (hn2 : (P2 i).length = (psK i).length)
    (hv1 : Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + W)
    (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c i (cn o) < pw 2 (s + W)) (hcn : cn o < pw 2 V)
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) (cn o) =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K (cn o)) :
    rdL xs k (binV (rA (P1 i) (sdec V o))) W [] = skHi s W (beta mw xw p b (pw 2 s) c i (cn o)) :=
  (Found.Pnp1827.slot_cellsV xs k psK P1 P2 s W K mw xw p b c (cn o) i (sdec V o) hi hn1 hn2 hv1 hv2
    (Found.Pnp1709.binV_sdec V o hcn) h1 hB hH).2.1

theorem hr_recsV (xs : List (List Bool)) (k : Nat) (psK P1 P2 : Nat -> List Bool) (s W K V T : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat)
    (lb : Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall i, i < T -> binV (lb i) <= pw 2 s)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length) (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + W)
    (hwV : w < pw 2 V)
    (hH : forall v, v <= w -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) v =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K v) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i))
        (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) W [])
        (skHi s W (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) W [])
        (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i)
        (fun j => nthL recs (8 * i + j)) := by
  obtain ⟨recs, hlen, hall, hrec⟩ := Found.Pnp1707.recs_honR mw xw p b s W T c w V lb hb h1 hW hS hB hL
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))))
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))))
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)
  refine ⟨recs, hlen, hall, fun i hi => ?_⟩
  have l0 : cn (cl0 mw xw p b (pw 2 s) c w i) <= w := Found.Pnp1822.cn_le _ w
  have l1 : cn (cl1 mw xw p b (pw 2 s) c w i) <= w := Found.Pnp1822.cn_le _ w
  rw [hi_claimV xs k psK P1 P2 s W K V mw xw p b c i _ (hTK i hi) (hn1 i) (hn2 i) (hv1 i) (hv2 i) h1 (hB i _)
      (Nat.lt_of_le_of_lt l0 hwV) (hH _ l0),
    hi_claimV xs k psK P1 P2 s W K V mw xw p b c i _ (hTK i hi) (hn1 i) (hn2 i) (hv1 i) (hv2 i) h1 (hB i _)
      (Nat.lt_of_le_of_lt l1 hwV) (hH _ l1)]
  exact hrec i hi

end Found.Pnp1830

#print axioms Found.Pnp1830.hi_claimV
#print axioms Found.Pnp1830.hr_recsV
