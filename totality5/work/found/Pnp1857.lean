/-
  T330 piece 1857. found/Pnp1857 -- record lists from the true high parts (route (a)-2, PNP_MAP note 91
  progress 515, completeness step H9d1e25-7v): the record check of register i of node w asks for the
  high parts at the claimed nodes. Their true values skHi s W (beta i (cn (cl0 w i))) do not depend on
  the witness string, so recs_honR (Pnp1707) gives a record list for them before any witness is built
  (recs_true). When the skeleton table is true up to w, the reads of the claimed high parts from the
  table are these true values (hi_claimV, Pnp1830), so the records pass the check over the table reads
  (rec_tab).

  recs_true, rec_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1830

namespace Found.Pnp1857

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1676 (RecOk)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1709 (sdec cn)

/-- The record check of register i of node w over the true high parts. -/
def RecT (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V : Nat) (c : Cfg) (w : Nat)
    (lb : Nat -> List Bool) (recs : List (List Bool)) (i : Nat) : Prop :=
  RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
    (skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))))
    (skHi s W (beta mw xw p b (pw 2 s) c i w))
    (skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))))
    (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i) (fun j => nthL recs (8 * i + j))

theorem recs_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W T : Nat) (c : Cfg) (w V : Nat)
    (lb : Nat -> List Bool) (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hW : s + 2 <= W) (hS : pw 2 s < pw 2 W)
    (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W))
    (hL : forall i, i < T -> binV (lb i) <= pw 2 s) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> RecT mw xw p b s W V c w lb recs i :=
  Found.Pnp1707.recs_honR mw xw p b s W T c w V lb hb h1 hW hS hB hL
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))))
    (fun i => skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))))
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl0 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)
    (fun i w' e => by show skHi s W (beta mw xw p b (pw 2 s) c i (cn (cl1 mw xw p b (pw 2 s) c w i))) = _; rw [e]; rfl)

theorem rec_tab (xs : List (List Bool)) (k : Nat) (psK P1 P2 : Nat -> List Bool) (s W K V : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat)
    (lb : Nat -> List Bool) (recs : List (List Bool)) (i : Nat) (hi : i < K)
    (hn1 : (P1 i).length = (psK i).length) (hn2 : (P2 i).length = (psK i).length)
    (hv1 : Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + W)
    (h1 : 1 <= pw 2 s) (hB : forall v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + W)) (hwV : w < pw 2 V)
    (hH : forall v, v <= w -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) v =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K v)
    (r : RecT mw xw p b s W V c w lb recs i) :
    RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
      (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) W [])
      (skHi s W (beta mw xw p b (pw 2 s) c i w))
      (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) W [])
      (skLo s W (beta mw xw p b (pw 2 s) c i w)) (lb i) (fun j => nthL recs (8 * i + j)) := by
  have l0 : cn (cl0 mw xw p b (pw 2 s) c w i) <= w := Found.Pnp1822.cn_le _ w
  have l1 : cn (cl1 mw xw p b (pw 2 s) c w i) <= w := Found.Pnp1822.cn_le _ w
  rw [Found.Pnp1830.hi_claimV xs k psK P1 P2 s W K V mw xw p b c i _ hi hn1 hn2 hv1 hv2 h1 (hB _)
      (Nat.lt_of_le_of_lt l0 hwV) (hH _ l0),
    Found.Pnp1830.hi_claimV xs k psK P1 P2 s W K V mw xw p b c i _ hi hn1 hn2 hv1 hv2 h1 (hB _)
      (Nat.lt_of_le_of_lt l1 hwV) (hH _ l1)]
  exact r

end Found.Pnp1857

#print axioms Found.Pnp1857.recs_true
#print axioms Found.Pnp1857.rec_tab
