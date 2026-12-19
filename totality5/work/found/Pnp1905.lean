/-
  T330 piece 1905. found/Pnp1905 -- the local rule F2 depends on the skeleton only up to its node
  (route (a)-2, PNP_MAP note 91 progress 572, completeness step H9d1e25-9y): under two skeletons equal
  at every node u <= w, the run from the window start of node w gives pointwise equal results
  (irunW_eqv, winCfg_eqv, Pnp1904), so each output cell outC (a window read below the window, a cell of
  the run above it; rdC_congr, Pnp1903) and each output list outL (Pnp1259) are the same (outC_congr,
  outL_congr). The local rule F2 (Pnp1261) of node j is built from these, the run's pc and register
  heights and the skeleton at j, so it is the same function value under the two skeletons (F2_congrH;
  node 0 does not read the skeleton). This is step (d) of the route (PNP_MAP progress 569): the
  checker's local rule on the block string's table skeleton equals the one on the fixed skeleton.

  outC_congr, outL_congr, F2_congrH.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1904
import found.Pnp1261
import found.Pnp753

namespace Found.Pnp1905

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1237 (irunW)
open Found.Pnp746 (winCfg)
open Found.Pnp740 (nthP)
open Found.Pnp1259 (outC outL)
open Found.Pnp1261 (F2)

section
variable (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
  (H H' : Nat -> List (Prod Nat Nat)) (vals : List Found.Pnp743.Val) (w : Nat)
  (hH : forall u, u <= w -> H u = H' u)
include hH

theorem run_regs (r : Nat) :
    (irunW mw xw p b (winCfg c sz H vals w)).regs r = (irunW mw xw p b (winCfg c sz H' vals w)).regs r :=
  (Found.Pnp1904.irunW_eqv mw xw p b _ _ (Found.Pnp1904.winCfg_eqv c sz H H' vals w hH)).2 r

theorem outC_congr (r i : Nat) : outC mw xw p b sz c H vals w r i = outC mw xw p b sz c H' vals w r i := by
  unfold outC
  rw [hH w (Nat.le_refl w)]
  cases Nat.blt i (nthP (H' w) r).1 with
  | true => exact Found.Pnp1903.rdC_congr c sz H H' vals w r i hH
  | false => exact congrArg (fun l => Found.Pnp672.cellB l (i - (nthP (H' w) r).1)) (run_regs mw xw p b sz c H H' vals w hH r)

theorem outL_congr (r : Nat) : outL mw xw p b sz c H vals w r = outL mw xw p b sz c H' vals w r := by
  unfold outL
  rw [run_regs mw xw p b sz c H H' vals w hH r, hH w (Nat.le_refl w)]
  exact Found.Pnp753.fL_congr _ _ _ _ (fun i => outC_congr mw xw p b sz c H H' vals w hH r i)

end

theorem F2_congrH (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (H H' : Nat -> List (Prod Nat Nat)) : forall (j : Nat) (vals : List Found.Pnp752.V2),
    (forall u, u <= j -> H u = H' u) -> F2 mw xw p b sz c k H j vals = F2 mw xw p b sz c k H' j vals
  | 0, _, _ => rfl
  | j + 1, vals, hH => by
    show (((irunW mw xw p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).pc,
        Found.Pnp743.gLL (fun r => outL mw xw p b sz c H (Found.Pnp752.mapFst vals) (j + 1) r) k),
        Found.Pnp750.skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) k) =
      (((irunW mw xw p b (winCfg c sz H' (Found.Pnp752.mapFst vals) (j + 1))).pc,
        Found.Pnp743.gLL (fun r => outL mw xw p b sz c H' (Found.Pnp752.mapFst vals) (j + 1) r) k),
        Found.Pnp750.skN sz (fun r => (nthP (H' (j + 1)) r).1 + ((irunW mw xw p b (winCfg c sz H' (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) k)
    have E := Found.Pnp1904.irunW_eqv mw xw p b _ _ (Found.Pnp1904.winCfg_eqv c sz H H' (Found.Pnp752.mapFst vals) (j + 1) hH)
    rw [E.1, Found.Pnp752.gLL_congr _ _ k (fun r _ => outL_congr mw xw p b sz c H H' (Found.Pnp752.mapFst vals) (j + 1) hH r),
      Found.Pnp753.skN_congr sz _ _ k (fun r _ => by rw [hH (j + 1) (Nat.le_refl _), E.2 r])]

end Found.Pnp1905

#print axioms Found.Pnp1905.run_regs
#print axioms Found.Pnp1905.outC_congr
#print axioms Found.Pnp1905.outL_congr
#print axioms Found.Pnp1905.F2_congrH
