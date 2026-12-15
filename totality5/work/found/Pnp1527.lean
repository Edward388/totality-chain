/-
  T330 piece 1527. found/Pnp1527 -- the end pc hypothesis of the padding induction from the pc
  checks (route (a)-2, PNP_MAP note 91 progress 159): for a listed block with node bits jv,
  binV jv = j + 1, the checks of c1_runP3 (Pnp1526) give: the clamped end pc of the run is the pc cell
  of jv, the predecessor bits d have binV d = j and |d| = W, the start pc is the pc cell of d and it is
  at most the program length. pc_both: in a closed program the run ends at pcTab (j + 1) and starts
  at pcTab j (Pnp1502, Pnp1516). pc_eqv: the same for any configuration equivalent to it (run_eqv,
  Pnp1262). win_pc: the start pc of the window configuration of node j + 1 (Pnp746.winCfg, first
  predecessor j by Pnp1287.prP) is the pc of the table value of j when j is covered (vw_tv,
  Pnp1479), that is pcT j. hpc_win: with pcT = pcTab, an equivalent configuration that passed the
  checks gives the hypothesis hpc of Pnp1492.pad_all for node j + 1.

  pc_both, pc_eqv, win_pc, hpc_win.
    * pc_both, pc_eqv, win_pc, hpc_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1516
import found.Pnp1479
import found.Pnp1262
import found.Pnp746

namespace Found.Pnp1527

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp774 (IIns binV)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP pc_item)
open Found.Pnp690 (look)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (lk vw)
open Found.Pnp1479 (tv vw_tv)
open Found.Pnp746 (winCfg)

/-- The checked pcs of one listed block: end pc pcTab (j + 1), start pc pcTab j. -/
theorem pc_both (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat) (c : Cfg)
    (k W : Nat) (ps jv d : List Bool) (j : Nat) (hl : jv.length = W) (hj : binV jv = j + 1)
    (hend : mnL (irunW m xs P b c).pc P.length = binV (rdL xs k (binV (rA ps jv)) W []))
    (hd : binV jv = binV d + 1) (hdl : d.length = W) (hst : c.pc = binV (rdL xs k (binV (rA ps d)) W []))
    (hle : c.pc <= P.length) :
    (irunW m xs P b c).pc = pcTab xs k W ps (j + 1) /\ c.pc = pcTab xs k W ps j := by
  refine ⟨?_, ?_⟩
  · rw [<- hj]; exact pc_item m xs P hP b c hle k W ps jv hl hend
  · have e : binV d = j := Nat.succ.inj (hd.symm.trans hj)
    have f : bitsW W j = d := by rw [<- e, <- hdl]; exact bitsW_binV d
    show _ = binV (rdL xs k (binV (rA ps (bitsW W j))) W [])
    rw [f]; exact hst

/-- The checked pcs carry over to an equivalent configuration. -/
theorem pc_eqv (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat) (c wc : Cfg)
    (he : Eqv c wc) (k W : Nat) (ps jv d : List Bool) (j : Nat) (hl : jv.length = W) (hj : binV jv = j + 1)
    (hend : mnL (irunW m xs P b c).pc P.length = binV (rdL xs k (binV (rA ps jv)) W []))
    (hd : binV jv = binV d + 1) (hdl : d.length = W) (hst : c.pc = binV (rdL xs k (binV (rA ps d)) W []))
    (hle : c.pc <= P.length) :
    (irunW m xs P b wc).pc = pcTab xs k W ps (j + 1) /\ wc.pc = pcTab xs k W ps j := by
  obtain ⟨e1, e2⟩ := pc_both m xs P hP b c k W ps jv d j hl hj hend hd hdl hst hle
  exact ⟨(Found.Pnp1262.run_eqv m xs P b c wc he).1.symm.trans e1, he.1.symm.trans e2⟩

/-- The start pc of a window configuration is the pc of the value of its first predecessor. -/
theorem win_pc0 (c : Cfg) (B : Nat) (H : Nat -> List (Prod Nat Nat)) (g : Nat -> V2) (j : Nat) (l : List Nat)
    (w : Nat) : (winCfg c B H (mapFst (look g (j :: l))) w).pc = (g j).1.1 := rfl

/-- The start pc of the window configuration of a block whose first predecessor j is covered. -/
theorem win_pc (c : Cfg) (B : Nat) (H : Nat -> List (Prod Nat Nat)) (xs : List (List Bool)) (k W nk : Nat)
    (Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (dv : V2) (J : Nat -> Bool)
    (wl : List (Prod Nat V2)) (hw : forall e, e ∈ wl -> e.2 = tv xs k W nk Ps pcT skT e.1) (j : Nat)
    (hc : J j = true \/ Exists fun a => lk wl j = some a) (l : List Nat) (w : Nat) :
    (winCfg c B H (mapFst (look (vw dv J (tv xs k W nk Ps pcT skT) wl) (j :: l))) w).pc = pcT j := by
  rw [win_pc0, vw_tv dv J (tv xs k W nk Ps pcT skT) wl hw j hc]
  rfl

/-- The hypothesis hpc of the padding induction for node j + 1 from the pc checks. -/
theorem hpc_win (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat) (cfg : Cfg)
    (c : Cfg) (B : Nat) (H : Nat -> List (Prod Nat Nat)) (k W nk : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (dv : V2) (J : Nat -> Bool) (wl : List (Prod Nat V2))
    (hw : forall e, e ∈ wl -> e.2 = tv xs k W nk Ps (pcTab xs k W ps) skT e.1) (j : Nat)
    (hc : J j = true \/ Exists fun a => lk wl j = some a) (l : List Nat)
    (heq : forall r, cfg.regs r =
      (winCfg c B H (mapFst (look (vw dv J (tv xs k W nk Ps (pcTab xs k W ps) skT) wl) (j :: l))) (j + 1)).regs r)
    (jv d : List Bool) (hl : jv.length = W) (hj : binV jv = j + 1)
    (hend : mnL (irunW m xs P b cfg).pc P.length = binV (rdL xs k (binV (rA ps jv)) W []))
    (hd : binV jv = binV d + 1) (hdl : d.length = W) (hst : cfg.pc = binV (rdL xs k (binV (rA ps d)) W []))
    (hle : cfg.pc <= P.length) :
    (irunW m xs P b
      (winCfg c B H (mapFst (look (vw dv J (tv xs k W nk Ps (pcTab xs k W ps) skT) wl) (j :: l))) (j + 1))).pc =
      pcTab xs k W ps (j + 1) := by
  have s := (pc_both m xs P hP b cfg k W ps jv d j hl hj hend hd hdl hst hle).2
  have wp := win_pc c B H xs k W nk Ps (pcTab xs k W ps) skT dv J wl hw j hc l (j + 1)
  exact (pc_eqv m xs P hP b cfg _ ⟨s.trans wp.symm, heq⟩ k W ps jv d j hl hj hend hd hdl hst hle).1

end Found.Pnp1527

#print axioms Found.Pnp1527.pc_both
#print axioms Found.Pnp1527.pc_eqv
#print axioms Found.Pnp1527.win_pc0
#print axioms Found.Pnp1527.win_pc
#print axioms Found.Pnp1527.hpc_win
