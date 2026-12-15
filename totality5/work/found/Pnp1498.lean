/-
  T330 piece 1498. found/Pnp1498 -- the strict readout of the goal block (route (a)-2, PNP_MAP
  note 91 progress 127): okOS is the readout through the claim table of Pnp1361.okOC with the
  padded compare okCP (Pnp1346) replaced by the strict compare okC (Pnp1332), which accepts the own
  slot only when after the source cells it holds the register bits and nothing more. A passed
  strict readout gives the own slot exactly as the cells f from lo' (out_claimS, by Pnp1332.chk_ok),
  and with the block run of F2 exactly the node value outL (Pnp1259) of register r (out_F2S, the
  strict form of Pnp1365.out_F2). So in the goal block the padding hypothesis and the length
  hypothesis of Pnp1496.tv_F2 both come from one passed strict readout (out_padS).

  okOS; out_claimS, out_F2S, out_padS.
    * okOS; out_claimS, out_F2S, out_padS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1497
import found.Pnp1365
import found.Pnp1332

namespace Found.Pnp1498

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp731 (nthC)
open Found.Pnp672 (cellB)
open Found.Pnp749 (fL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC)
open Found.Pnp1332 (okC chk_ok)
open Found.Pnp1338 (decC validB)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC optB)
open Found.Pnp743 (Val rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1259 (outC outL)
open Found.Pnp1475 (PadO)
open Found.Pnp1495 (app_nil)

/-- The strict readout through the claim table. -/
def okOS (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool) : Bool :=
  optB (fixC (rdL xs k (binV (rA psC jv)) W [])) && validB (lstC xs k W psC ps jv) &&
    validB (ownO xs k W ps jv) &&
    okC (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) (decC (lstC xs k W psC ps jv)))
      (decC (ownO xs k W ps jv)) u

/-- A passed strict readout: the own slot is exactly the cells. -/
theorem out_claimS (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool)
    (hok : okOS xs k pos w W psC ps jv u = true) (f : Nat -> Option Bool) (lo' : Nat)
    (h1 : forall e, e < binV (fldA xs k pos w 1) ->
      f (lo' + e) = nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e))
    (h2 : forall e, e < u.length -> f (lo' + binV (fldA xs k pos w 1) + e) = cellB u e) :
    decC (ownO xs k W ps jv) = fL f lo' (binV (fldA xs k pos w 1) + u.length) :=
  chk_ok f lo' (binV (fldA xs k pos w 1)) (binV (fldA xs k pos w 0)) _ _ u h1 h2
    (Found.Pnp1364.andR _ _ hok)

/-- A passed strict readout gives the F2 node value with no padding. -/
theorem out_F2S (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat))
    (vals : List Val) (wn r : Nat)
    (hok : okOS xs k pos w W psC ps jv ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) = true)
    (hlo : segI sz (nthP (H wn) r).1 * sz + binV (fldA xs k pos w 1) = (nthP (H wn) r).1)
    (hsrc : forall e, e < binV (fldA xs k pos w 1) ->
      rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) =
        nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e)) :
    decC (ownO xs k W ps jv) = outL mw xw p b sz c H vals wn r := by
  have h1 : forall e, e < binV (fldA xs k pos w 1) ->
      outC mw xw p b sz c H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) =
        nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e) := fun e he => by
    have lt : segI sz (nthP (H wn) r).1 * sz + e < (nthP (H wn) r).1 := by
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _) (Nat.le_of_eq hlo)
    show (match Nat.blt (segI sz (nthP (H wn) r).1 * sz + e) (nthP (H wn) r).1 with
      | true => rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e)
      | false => _) = _
    rw [Found.Pnp1365.blt_t _ _ lt]; exact hsrc e he
  have h2 : forall e, e < ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length ->
      outC mw xw p b sz c H vals wn r (segI sz (nthP (H wn) r).1 * sz + binV (fldA xs k pos w 1) + e) =
        cellB ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) e := fun e _ => by
    rw [hlo]
    show (match Nat.blt ((nthP (H wn) r).1 + e) (nthP (H wn) r).1 with
      | true => _
      | false => cellB ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) ((nthP (H wn) r).1 + e - (nthP (H wn) r).1)) = _
    rw [Found.Pnp1365.blt_f, Found.Pnp1316.add_sub_l]
  rw [out_claimS xs k pos w W psC ps jv _ hok (outC mw xw p b sz c H vals wn r)
    (segI sz (nthP (H wn) r).1 * sz) h1 h2]
  show _ = fL (outC mw xw p b sz c H vals wn r) (segI sz (nthP (H wn) r).1 * sz)
    ((nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length - segI sz (nthP (H wn) r).1 * sz)
  have e : (nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length - segI sz (nthP (H wn) r).1 * sz =
      binV (fldA xs k pos w 1) + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length := by
    have f : (nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length =
        segI sz (nthP (H wn) r).1 * sz + (binV (fldA xs k pos w 1) + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length) := by
      rw [<- Nat.add_assoc, hlo]
    rw [f]; exact Found.Pnp1316.add_sub_l _ _
  rw [e]

/-- The padding and the length hypotheses of tv_F2 from one strict readout. -/
theorem out_padS (l l' : List (Option Bool)) (h : l' = l) : PadO l l' /\ l.length = l'.length :=
  ⟨⟨0, by rw [h, app_nil]⟩, by rw [h]⟩

end Found.Pnp1498

#print axioms Found.Pnp1498.out_claimS
#print axioms Found.Pnp1498.out_F2S
#print axioms Found.Pnp1498.out_padS
