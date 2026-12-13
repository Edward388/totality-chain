/-
  T330 piece 1365. found/Pnp1365 -- a passed readout gives the F2 node value (route (a)-2, step
  (viii), PNP_MAP note 91 progress 58, part (v)): out_F2: when the readout of register r of block wn
  passes okOC with the final register of the block run irunW on winCfg, the count field n is the
  distance from the segment start segI sz lo * sz to the start lo of the register (hlo), and the n
  claimed source cells after the skip field are the predecessor cells rdC of the window (hsrc), the
  own slot of register r decodes to outL (Pnp1259, the node value of F2) followed by none cells.
  blt_t, blt_f: Nat.blt on a smaller and on a not smaller number).

  blt_t, blt_f, out_F2.
    * out_F2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1364
import found.Pnp1259

namespace Found.Pnp1365

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp731 (nthC)
open Found.Pnp672 (cellB)
open Found.Pnp749 (fL)
open Found.Pnp1237 (irunW)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp743 (Val rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1259 (outC outL)

theorem blt_t (a b : Nat) (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_f (a e : Nat) : Nat.blt (a + e) a = false := by
  cases h : Nat.blt (a + e) a with
  | false => rfl
  | true =>
    have t : a + e + 1 <= a := Nat.le_of_ble_eq_true h
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_right (a + 1) e) (Nat.le_of_eq (Nat.add_right_comm a 1 e))) t)
      (Nat.not_succ_le_self a)

/-- A passed readout gives the F2 node value padded with none cells. -/
theorem out_F2 (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat))
    (vals : List Val) (wn r : Nat)
    (hok : okOC xs k pos w W psC ps jv ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) = true)
    (hlo : segI sz (nthP (H wn) r).1 * sz + binV (fldA xs k pos w 1) = (nthP (H wn) r).1)
    (hsrc : forall e, e < binV (fldA xs k pos w 1) ->
      rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) =
        nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e)) :
    Exists fun k' => decC (ownO xs k W ps jv) = appO (outL mw xw p b sz c H vals wn r) (nN k') := by
  have h1 : forall e, e < binV (fldA xs k pos w 1) ->
      outC mw xw p b sz c H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) =
        nthC (decC (lstC xs k W psC ps jv)) (binV (fldA xs k pos w 0) + e) := fun e he => by
    have lt : segI sz (nthP (H wn) r).1 * sz + e < (nthP (H wn) r).1 := by
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _) (Nat.le_of_eq hlo)
    show (match Nat.blt (segI sz (nthP (H wn) r).1 * sz + e) (nthP (H wn) r).1 with
      | true => rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e)
      | false => _) = _
    rw [blt_t _ _ lt]; exact hsrc e he
  have h2 : forall e, e < ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length ->
      outC mw xw p b sz c H vals wn r (segI sz (nthP (H wn) r).1 * sz + binV (fldA xs k pos w 1) + e) =
        cellB ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) e := fun e _ => by
    rw [hlo]
    show (match Nat.blt ((nthP (H wn) r).1 + e) (nthP (H wn) r).1 with
      | true => _
      | false => cellB ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) ((nthP (H wn) r).1 + e - (nthP (H wn) r).1)) = _
    rw [blt_f, Found.Pnp1316.add_sub_l]
  obtain ⟨k', hk⟩ := Found.Pnp1364.out_claim xs k pos w W psC ps jv _ hok (outC mw xw p b sz c H vals wn r)
    (segI sz (nthP (H wn) r).1 * sz) h1 h2
  refine ⟨k', ?_⟩
  rw [hk]
  show _ = appO (fL (outC mw xw p b sz c H vals wn r) (segI sz (nthP (H wn) r).1 * sz)
    ((nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length - segI sz (nthP (H wn) r).1 * sz)) (nN k')
  have e : (nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length - segI sz (nthP (H wn) r).1 * sz =
      binV (fldA xs k pos w 1) + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length := by
    have f : (nthP (H wn) r).1 + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length =
        segI sz (nthP (H wn) r).1 * sz + (binV (fldA xs k pos w 1) + ((irunW mw xw p b (winCfg c sz H vals wn)).regs r).length) := by
      rw [<- Nat.add_assoc, hlo]
    rw [f]; exact Found.Pnp1316.add_sub_l _ _
  rw [e]

end Found.Pnp1365

#print axioms Found.Pnp1365.blt_t
#print axioms Found.Pnp1365.blt_f
#print axioms Found.Pnp1365.out_F2
