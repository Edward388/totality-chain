/-
  T330 piece 1784. found/Pnp1784 -- a block value depends on its predecessor values only through
  reads (route (a)-2, PNP_MAP note 91 progress 435, completeness step H9b1): the value F2 (Pnp1261)
  of a block j + 1 runs the program on the window configuration, whose pc and cells are reads of the
  predecessor values (rdC); when two predecessor value lists have the same reads (ReadEq, Pnp1741) the
  window configurations agree on the registers below k (win_vals), so do the runs (run_eqvK, Pnp1256),
  and so does every part of the block value: the pc, the node outputs (outC reads the window below
  the skeleton start and the run above it) and the next skeleton (f2_read). With node 0 outside the
  certificate J (Pnp1777) the checker reads node 0 from zero table cells and the certificate from the
  witness value; these reads agree (Pnp1778), so the block values agree.

  fL_congr, skN_congr, f2_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1741
import found.Pnp1261
import found.Pnp1388

namespace Found.Pnp1784

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp740 (nthP)
open Found.Pnp743 (Val gLL)
open Found.Pnp744 (EqvK)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2)
open Found.Pnp1741 (ReadEq)

theorem fL_congr (f g : Nat -> Option Bool) : forall (n lo : Nat), (forall i, f i = g i) ->
    Found.Pnp749.fL f lo n = Found.Pnp749.fL g lo n
  | 0, _, _ => rfl
  | n + 1, lo, h => by
    show f lo :: Found.Pnp749.fL f (lo + 1) n = g lo :: Found.Pnp749.fL g (lo + 1) n
    rw [h lo, fL_congr f g n (lo + 1) h]

theorem skN_congr (b : Nat) (f g : Nat -> Nat) (k : Nat) (h : forall r, r < k -> f r = g r) :
    Found.Pnp750.skN b f k = Found.Pnp750.skN b g k := by
  show Found.Pnp740.skL _ k = Found.Pnp740.skL _ k
  apply Found.Pnp1388.skL_congr
  intro r hr
  rw [h r hr]

theorem f2_read (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat)
    (hok : ProgOK mw xw p k) (H : Nat -> List (Prod Nat Nat)) (j : Nat) (vals vals' : List V2)
    (h : ReadEq k (mapFst vals) (mapFst vals')) :
    F2 mw xw p b sz c k H (j + 1) vals = F2 mw xw p b sz c k H (j + 1) vals' := by
  have E := Found.Pnp1256.run_eqvK mw xw p k hok b _ _
    (Found.Pnp1741.win_vals c sz H (mapFst vals) (mapFst vals') k (j + 1) h)
  show (((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals) (j + 1))).pc,
      gLL (fun r => Found.Pnp1259.outL mw xw p b sz c H (mapFst vals) (j + 1) r) k),
    Found.Pnp750.skN sz (fun r => (nthP (H (j + 1)) r).1 +
      ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals) (j + 1))).regs r).length) k) =
    (((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals') (j + 1))).pc,
      gLL (fun r => Found.Pnp1259.outL mw xw p b sz c H (mapFst vals') (j + 1) r) k),
    Found.Pnp750.skN sz (fun r => (nthP (H (j + 1)) r).1 +
      ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals') (j + 1))).regs r).length) k)
  have hout : forall r, r < k -> Found.Pnp1259.outL mw xw p b sz c H (mapFst vals) (j + 1) r =
      Found.Pnp1259.outL mw xw p b sz c H (mapFst vals') (j + 1) r := by
    intro r hr
    show Found.Pnp749.fL (Found.Pnp1259.outC mw xw p b sz c H (mapFst vals) (j + 1) r) _
        ((nthP (H (j + 1)) r).1 + ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals) (j + 1))).regs r).length - _) =
      Found.Pnp749.fL (Found.Pnp1259.outC mw xw p b sz c H (mapFst vals') (j + 1) r) _
        ((nthP (H (j + 1)) r).1 + ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals') (j + 1))).regs r).length - _)
    rw [E.2 r hr]
    apply fL_congr
    intro i
    show (match Nat.blt i (nthP (H (j + 1)) r).1 with
      | true => Found.Pnp743.rdC c sz H (mapFst vals) (j + 1) r i
      | false => Found.Pnp672.cellB ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals) (j + 1))).regs r) (i - (nthP (H (j + 1)) r).1)) =
      (match Nat.blt i (nthP (H (j + 1)) r).1 with
      | true => Found.Pnp743.rdC c sz H (mapFst vals') (j + 1) r i
      | false => Found.Pnp672.cellB ((Found.Pnp1237.irunW mw xw p b (Found.Pnp746.winCfg c sz H (mapFst vals') (j + 1))).regs r) (i - (nthP (H (j + 1)) r).1))
    rw [Found.Pnp1741.rdC_vals c sz H (mapFst vals) (mapFst vals') k (j + 1) r i hr h, E.2 r hr]
  rw [E.1, Found.Pnp752.gLL_congr _ _ k hout,
    skN_congr sz _ _ k (fun r hr => by rw [E.2 r hr])]

end Found.Pnp1784

#print axioms Found.Pnp1784.fL_congr
#print axioms Found.Pnp1784.skN_congr
#print axioms Found.Pnp1784.f2_read
