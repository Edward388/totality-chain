/-
  T330 piece 1545. found/Pnp1545 -- the next skeleton cell from the check (route (a)-2, PNP_MAP note 91
  progress 178, step (c2-c)): the hypothesis hsk of goal_tv (Pnp1533). The decoded own slot of
  register r is the node value outL (out_F2S, Pnp1498), whose length is the bottom of the cell
  (j + 1, r) plus |regs r| minus segI(bottom) 2^s (len_outL). With the node number jv of value j + 1,
  the slot bits of every register r < K and the entry equations SkEq of every r < K (the passed
  check skall_run, Pnp1543), sk_hsk: the skeleton cell j + 2 of the table is skN 2^s of
  bottom (j + 1, r) + |regs r| (skH_skN, Pnp1494, with sk_entry, Pnp1544, for every entry).

  len_outL, bot_tb, sk_hsk.
    * len_outL, sk_hsk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1544
import found.Pnp1494
import found.Pnp1259

namespace Found.Pnp1545

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp743 (Val)
open Found.Pnp750 (skN)
open Found.Pnp1237 (irunW)
open Found.Pnp746 (winCfg)
open Found.Pnp1259 (outL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (cPos tbT)
open Found.Pnp1543 (SkEq)

/-- The length of the node value. -/
theorem len_outL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat) :
    (outL mw xw p b sz c H vals w r).length =
      (nthP (H w) r).1 + ((irunW mw xw p b (winCfg c sz H vals w)).regs r).length - segI sz (nthP (H w) r).1 * sz :=
  Found.Pnp1332.len_fL' _ _ _

/-- The bottom of a table cell. -/
theorem bot_tb (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K w r : Nat) (hr : r < K) :
    (nthP (skH s K (tbT xs k psK s W W) w) r).1 =
      binV (tbT xs k psK s W W w r).1 + pw 2 s * binV (tbT xs k psK s W W w r).2.1 := by
  rw [Found.Pnp1387.skH_cell s K _ w r hr]

/-- The next skeleton cell from the passed check. -/
theorem sk_hsk (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K j : Nat)
    (ps1 ps2 ps3 : Nat -> List Bool) (jv : List Bool) (hp : binV jv = j + 1)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (vals : List Val)
    (hl1 : forall r, r < K -> (ps1 r).length = (psK r).length) (hl2 : forall r, r < K -> (ps2 r).length = (psK r).length)
    (hv1 : forall r, r < K -> Found.Pnp676.val (ps1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, r < K -> Found.Pnp676.val (ps2 r) = Found.Pnp676.val (psK r) + s + W)
    (E : forall r, r < K -> SkEq xs k s W (psK r) (ps1 r) (ps2 r) (ps3 r) jv)
    (hown : forall r, r < K -> decC (rdL xs k (binV (rA (ps3 r) jv)) W []) =
      outL mw xw p b (pw 2 s) c (skH s K (tbT xs k psK s W W)) vals (j + 1) r) :
    skH s K (tbT xs k psK s W W) (j + 1 + 1) =
      skN (pw 2 s) (fun r => (nthP (skH s K (tbT xs k psK s W W) (j + 1)) r).1 +
        ((irunW mw xw p b (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (j + 1))).regs r).length) K := by
  have T : forall r, r < K -> _ := fun r hr =>
    Found.Pnp1544.sk_entry xs k psK s W r (j + 1)
      ((irunW mw xw p b (winCfg c (pw 2 s) (skH s K (tbT xs k psK s W W)) vals (j + 1))).regs r).length
      (ps1 r) (ps2 r) (ps3 r) jv (hl1 r hr) (hl2 r hr) (hv1 r hr) (hv2 r hr) hp (E r hr)
      (by rw [hown r hr, len_outL, bot_tb xs k psK s W K (j + 1) r hr])
  apply Found.Pnp1494.skH_skN s K (pw 2 s) (tbT xs k psK s W W) _ (j + 1 + 1)
  · intro r hr
    rw [bot_tb xs k psK s W K (j + 1) r hr]
    exact (T r hr).1
  · intro r hr
    exact (T r hr).2

end Found.Pnp1545

#print axioms Found.Pnp1545.len_outL
#print axioms Found.Pnp1545.bot_tb
#print axioms Found.Pnp1545.sk_hsk
