/-
  T330 piece 1387. found/Pnp1387 -- the skeleton read off a table (route (a)-2, step (viii), PNP_MAP
  note 91 progress 73): the guessed skeleton of the Sigma_2 form is decoded from a table tb of cells
  (low, high, length) for node w and register r: skH s K tb w lists, for r < K, the start
  binV low + 2^s binV high and the length binV length (skH_cell, through Pnp740.nthP_skL), so the
  hypotheses hlo and hlb of fld_win (Pnp1383) hold by the decoding. tbH: the honest table of a
  skeleton H with starts below 2^wd and lengths below 2^L (cells of Pnp1386); hon_cell: decoding it
  gives H back at every register r < K).

  Cell, skH, tbH; pair_eta, skH_cell, hon_cell.
    * skH, tbH; skH_cell, hon_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1386

namespace Found.Pnp1387

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp740 (nthP skL nthP_skL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1386 (tkB dpB)

/-- A skeleton cell: low bits, high bits and length bits of a window. -/
abbrev Cell := Prod (List Bool) (Prod (List Bool) (List Bool))

def skH (s K : Nat) (tb : Nat -> Nat -> Cell) (w : Nat) : List (Prod Nat Nat) :=
  skL (fun r => (binV (tb w r).1 + pw 2 s * binV (tb w r).2.1, binV (tb w r).2.2)) K

def tbH (s wd L : Nat) (H : Nat -> List (Prod Nat Nat)) (w r : Nat) : Cell :=
  (tkB s (bitsW wd (nthP (H w) r).1), dpB s (bitsW wd (nthP (H w) r).1), bitsW L (nthP (H w) r).2)

theorem pair_eta : forall p : Prod Nat Nat, (p.1, p.2) = p
  | (_, _) => rfl

theorem skH_cell (s K : Nat) (tb : Nat -> Nat -> Cell) (w r : Nat) (hr : r < K) :
    nthP (skH s K tb w) r = (binV (tb w r).1 + pw 2 s * binV (tb w r).2.1, binV (tb w r).2.2) :=
  nthP_skL _ K r hr

/-- Decoding the honest table gives the skeleton back. -/
theorem hon_cell (s wd L K : Nat) (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (hr : r < K) (hs : s <= wd)
    (hlo : (nthP (H w) r).1 < pw 2 wd) (hle : (nthP (H w) r).2 < pw 2 L) :
    nthP (skH s K (tbH s wd L H) w) r = nthP (H w) r /\ ((tbH s wd L H w r).1).length = s := by
  have c := Found.Pnp1386.cell_lo s wd _ hs hlo
  refine ⟨?_, c.1⟩
  rw [skH_cell s K _ w r hr]
  show (binV (tkB s (bitsW wd (nthP (H w) r).1)) + pw 2 s * binV (dpB s (bitsW wd (nthP (H w) r).1)),
    binV (bitsW L (nthP (H w) r).2)) = nthP (H w) r
  refine Eq.trans ?_ (pair_eta (nthP (H w) r))
  rw [<- c.2, Found.Pnp1386.cell_len L _ hle]

end Found.Pnp1387

#print axioms Found.Pnp1387.pair_eta
#print axioms Found.Pnp1387.skH_cell
#print axioms Found.Pnp1387.hon_cell
