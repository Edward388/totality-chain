/-
  T330 piece 1822. found/Pnp1822 -- the honest records with the high chunks read at the decoded claims
  (route (a)-2, PNP_MAP note 91 progress 479, completeness step H9d1e24-2): recs_honR (Pnp1707) takes
  the source high chunks H0 i, H1 i as any lists equal to skHi of the window start at the claimed node
  whenever there is a claim. Taking H0 i = skHi at the node cn (cl0 w i) (node 0 for no claim, Pnp1709)
  meets that condition for every i (cn_claim). The claimed node is at most w (lastB_some), so when the
  table skeleton is the true skeleton at every node up to w, the high start slot of register i read
  through the decoded claim sdec V (cl0 w i) is exactly that chunk (hi_claim, slot_cells of Pnp1820).
  Together: there is an honest record list whose record checks hold with the high chunks the checker
  reads through the decoded claims (hr_recs) -- the RecOk part of HR in honI_item3 (Pnp1712).

  cn_le, hi_claim, hr_recs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1707
import found.Pnp1820
import found.Pnp1709

namespace Found.Pnp1822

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

theorem cn_le (q : Nat -> Bool) (w : Nat) : cn (Found.Pnp692.lastB q w) <= w := by
  cases e : Found.Pnp692.lastB q w with
  | none => exact Nat.zero_le w
  | some w' => exact Nat.le_of_lt (Found.Pnp692.lastB_some q w w' e).1

theorem hi_claim (xs : List (List Bool)) (k : Nat) (psK Hh : Nat -> List Bool) (s W K Lp B V : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (i : Nat) (o : Option Nat)
    (hi : i < K) (hK : psK i = bin Lp (i * B)) (hHh : Hh i = bin Lp (i * B + s)) (hfit : i * B + s + W < p2 Lp)
    (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c i (cn o) < pw 2 (s + W)) (hcn : cn o < pw 2 V)
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) (cn o) =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K (cn o)) :
    rdL xs k (binV (rA (Hh i) (sdec V o))) W [] = skHi s W (beta mw xw p b (pw 2 s) c i (cn o)) := by
  rw [hHh]
  exact (Found.Pnp1820.slot_cells xs k psK s W K Lp B mw xw p b c (cn o) i (sdec V o) hi hK hfit
    (Found.Pnp1709.binV_sdec V o hcn) h1 hB hH).2.1

theorem hr_recs (xs : List (List Bool)) (k : Nat) (psK Hh : Nat -> List Bool) (s W K Lp B V T : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat)
    (lb : Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall i, i < T -> binV (lb i) <= pw 2 s)
    (hTK : forall i, i < T -> i < K) (hK : forall i, psK i = bin Lp (i * B))
    (hHh : forall i, Hh i = bin Lp (i * B + s)) (hfit : forall i, i < T -> i * B + s + W < p2 Lp)
    (hwV : w < pw 2 V)
    (hH : forall v, v <= w -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) v =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K v) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i))
        (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) W [])
        (skHi s W (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) W [])
        (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i)
        (fun j => nthL recs (8 * i + j)) := by
  obtain ⟨recs, hlen, hall, hrec⟩ := Found.Pnp1707.recs_honR mw xw p b s W T c w V lb hb h1 hW hS hB hL
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))))
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))))
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)
  refine ⟨recs, hlen, hall, fun i hi => ?_⟩
  have l0 : cn (cl0 mw xw p b (pw 2 s) c w i) <= w := cn_le _ w
  have l1 : cn (cl1 mw xw p b (pw 2 s) c w i) <= w := cn_le _ w
  rw [hi_claim xs k psK Hh s W K Lp B V mw xw p b c i _ (hTK i hi) (hK i) (hHh i) (hfit i hi) h1 (hB i _)
      (Nat.lt_of_le_of_lt l0 hwV) (hH _ l0),
    hi_claim xs k psK Hh s W K Lp B V mw xw p b c i _ (hTK i hi) (hK i) (hHh i) (hfit i hi) h1 (hB i _)
      (Nat.lt_of_le_of_lt l1 hwV) (hH _ l1)]
  exact hrec i hi

end Found.Pnp1822

#print axioms Found.Pnp1822.cn_le
#print axioms Found.Pnp1822.hi_claim
#print axioms Found.Pnp1822.hr_recs
