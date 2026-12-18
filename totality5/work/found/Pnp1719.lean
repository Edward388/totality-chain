/-
  T330 piece 1719. found/Pnp1719 -- runs that read only the first strings (route (a)-2, PNP_MAP note 91
  progress 368, completeness step H6t-4): the checker runs the simulated program on its own input list
  xs = [x, y, z] while the IRM run reads the list xw; the program reads only string 0 (PNP_MAP progress
  39). RdBelow p K says every read instruction rdx of p reads a string below K; when two lists agree on
  every cell of the strings below K (Agree), one step and every run of irunW (Pnp1237) are the same on
  both lists (stepW_agree, runW_agree). So the end pc and registers of a block simulation do not depend
  on the strings y, z after x.

  RdBelow, AgreeB, outW_agree, stepW_agree, runW_agree.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1237

namespace Found.Pnp1719

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (strAt binV IIns inthI)
open Found.Pnp1237 (outW iexecW istepW irunW)

/-- Every read instruction of p reads a string below K. -/
def RdBelow (p : List IIns) (K : Nat) : Prop :=
  forall pc k i e z o, inthI p pc = some (IIns.rdx k i e z o) -> k < K

/-- Two lists agree on every cell of the strings below K. -/
def AgreeB (xs ys : List (List Bool)) (K : Nat) : Prop :=
  forall k j, k < K -> strAt xs k j = strAt ys k j

theorem outW_agree (m : Nat) (xs ys : List (List Bool)) (K : Nat) (h : AgreeB xs ys K) (regs : Nat -> List Bool)
    (k i : Nat) (hk : k < K) : outW m xs regs k i = outW m ys regs k i := by
  show (match Found.Pnp1234.dp m (regs i) with
    | [] => strAt xs k (binV (regs i))
    | _ :: _ => none) = (match Found.Pnp1234.dp m (regs i) with
    | [] => strAt ys k (binV (regs i))
    | _ :: _ => none)
  cases Found.Pnp1234.dp m (regs i) with
  | nil => exact h k _ hk
  | cons _ _ => rfl

theorem stepW_agree (m : Nat) (xs ys : List (List Bool)) (p : List IIns) (K : Nat) (hp : RdBelow p K)
    (h : AgreeB xs ys K) (c : Cfg) : istepW m xs p c = istepW m ys p c := by
  show iexecW m xs c (inthI p c.pc) = iexecW m ys c (inthI p c.pc)
  cases e : inthI p c.pc with
  | none => rfl
  | some ins =>
    cases ins with
    | base _ => rfl
    | rdx k i a z o =>
      show (match outW m xs c.regs k i with
        | none => Cfg.mk a c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs) = (match outW m ys c.regs k i with
        | none => Cfg.mk a c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs)
      rw [outW_agree m xs ys K h c.regs k i (hp c.pc k i a z o e)]

theorem runW_agree (m : Nat) (xs ys : List (List Bool)) (p : List IIns) (K : Nat) (hp : RdBelow p K)
    (h : AgreeB xs ys K) : forall (n : Nat) (c : Cfg), irunW m xs p n c = irunW m ys p n c
  | 0, _ => rfl
  | n + 1, c => by
    show irunW m xs p n (istepW m xs p c) = irunW m ys p n (istepW m ys p c)
    rw [stepW_agree m xs ys p K hp h c]
    exact runW_agree m xs ys p K hp h n _

end Found.Pnp1719

#print axioms Found.Pnp1719.outW_agree
#print axioms Found.Pnp1719.stepW_agree
#print axioms Found.Pnp1719.runW_agree
