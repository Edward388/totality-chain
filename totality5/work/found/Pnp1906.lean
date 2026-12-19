/-
  T330 piece 1906. found/Pnp1906 -- the local rule F2 on the block string is that on the witness-free
  list (route (a)-2, PNP_MAP note 91 progress 573, completeness step H9d1e25-9z): the checker of goal
  block j + 1 runs on its own honest string xs_j, while the induction frame fixes the witness-free list
  xs0. The two agree on every string the program reads (RdK, Pnp1860), so the short-read runs are the
  same (run_congr), hence the output cells and lists (outC_xs, outL_xs) and the true start values of
  node 0 (st_congr with valT_eq, skT_eq of Pnp1879), and the local rule F2 (Pnp1261) is the same value
  on the two lists at every node (F2_xs).

  outC_xs, outL_xs, F2_xs.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1905
import found.Pnp1879

namespace Found.Pnp1906

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1237 (irunW)
open Found.Pnp746 (winCfg)
open Found.Pnp740 (nthP)
open Found.Pnp1259 (outC outL)
open Found.Pnp1261 (F2)

section
variable (mw : Nat) (xs xs0 : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
  (hR : Found.Pnp1860.RdK p xs xs0)
include hR

theorem outC_xs (H : Nat -> List (Prod Nat Nat)) (vals : List Found.Pnp743.Val) (w r i : Nat) :
    outC mw xs p b sz c H vals w r i = outC mw xs0 p b sz c H vals w r i := by
  unfold outC
  rw [Found.Pnp1860.run_congr mw p xs xs0 hR b (winCfg c sz H vals w)]

theorem outL_xs (H : Nat -> List (Prod Nat Nat)) (vals : List Found.Pnp743.Val) (w r : Nat) :
    outL mw xs p b sz c H vals w r = outL mw xs0 p b sz c H vals w r := by
  unfold outL
  rw [Found.Pnp1860.run_congr mw p xs xs0 hR b (winCfg c sz H vals w)]
  exact Found.Pnp753.fL_congr _ _ _ _ (fun i => outC_xs mw xs xs0 p b sz c hR H vals w r i)

theorem F2_xs (k : Nat) (H : Nat -> List (Prod Nat Nat)) :
    forall (j : Nat) (vals : List Found.Pnp752.V2), F2 mw xs p b sz c k H j vals = F2 mw xs0 p b sz c k H j vals
  | 0, _ => by
    show (Found.Pnp1255.valT mw xs p b sz c k 0, Found.Pnp1254.skT mw xs p b sz c k 1) =
      (Found.Pnp1255.valT mw xs0 p b sz c k 0, Found.Pnp1254.skT mw xs0 p b sz c k 1)
    rw [Found.Pnp1879.valT_eq mw xs xs0 p b c (Found.Pnp1860.st_congr mw p b xs xs0 hR c) sz k 0,
      Found.Pnp1879.skT_eq mw xs xs0 p b c (Found.Pnp1860.st_congr mw p b xs xs0 hR c) sz k 1]
  | j + 1, vals => by
    show (((irunW mw xs p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).pc,
        Found.Pnp743.gLL (fun r => outL mw xs p b sz c H (Found.Pnp752.mapFst vals) (j + 1) r) k),
        Found.Pnp750.skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xs p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) k) =
      (((irunW mw xs0 p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).pc,
        Found.Pnp743.gLL (fun r => outL mw xs0 p b sz c H (Found.Pnp752.mapFst vals) (j + 1) r) k),
        Found.Pnp750.skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xs0 p b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1))).regs r).length) k)
    rw [Found.Pnp1860.run_congr mw p xs xs0 hR b (winCfg c sz H (Found.Pnp752.mapFst vals) (j + 1)),
      Found.Pnp752.gLL_congr _ _ k (fun r _ => outL_xs mw xs xs0 p b sz c hR H (Found.Pnp752.mapFst vals) (j + 1) r)]

end

end Found.Pnp1906

#print axioms Found.Pnp1906.outC_xs
#print axioms Found.Pnp1906.outL_xs
#print axioms Found.Pnp1906.F2_xs
