/-
  T330 piece 1791. found/Pnp1791 -- the table fact of a node from its goal check (route (a)-2,
  PNP_MAP note 91 progress 446, completeness step H9d1d): the strict readout check okOS (Pnp1498) that
  the goal check of a block runs for each register passes only when the own cells of the node are a
  valid cell code (ok_valid) and decode exactly to the node output of the block (out_F2S, Pnp1498).
  So a passed goal check gives the table fact of the node for every register r < K (tab_goal): its
  own cells at the node bits jv are valid and decode to the output outL of the block on the window of
  the skeleton and predecessor values.

  and_l, and_r, ok_valid, tab_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1498

namespace Found.Pnp1791

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp731 (nthC)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1338 (decC validB)
open Found.Pnp1339 (fldA)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)
open Found.Pnp743 (Val rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1259 (outL)

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem ok_valid (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u : List Bool)
    (h : Found.Pnp1498.okOS xs k pos w W psC ps jv u = true) : validB (ownO xs k W ps jv) = true :=
  and_r _ _ (and_l _ _ h)

theorem tab_goal (xs : List (List Bool)) (k W K : Nat) (pos : Nat -> Nat) (w : Nat)
    (psC Ps : Nat -> List Bool) (jv : List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat))
    (vals : List Val) (wn : Nat)
    (hok : forall r, r < K -> Found.Pnp1498.okOS xs k (pos r) w W (psC r) (Ps r) jv
      ((irunW mw xw p b (winCfg c sz H vals wn)).regs r) = true)
    (hlo : forall r, r < K -> segI sz (nthP (H wn) r).1 * sz + binV (fldA xs k (pos r) w 1) = (nthP (H wn) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (pos r) w 1) ->
      rdC c sz H vals wn r (segI sz (nthP (H wn) r).1 * sz + e) =
        nthC (decC (lstC xs k W (psC r) (Ps r) jv)) (binV (fldA xs k (pos r) w 0) + e)) :
    forall r, r < K -> validB (ownO xs k W (Ps r) jv) = true /\
      decC (ownO xs k W (Ps r) jv) = outL mw xw p b sz c H vals wn r :=
  fun r hr => ⟨ok_valid xs k (pos r) w W (psC r) (Ps r) jv _ (hok r hr),
    Found.Pnp1498.out_F2S xs k (pos r) w W (psC r) (Ps r) jv mw xw p b sz c H vals wn r (hok r hr) (hlo r hr) (hsrc r hr)⟩

end Found.Pnp1791

#print axioms Found.Pnp1791.and_l
#print axioms Found.Pnp1791.and_r
#print axioms Found.Pnp1791.ok_valid
#print axioms Found.Pnp1791.tab_goal
