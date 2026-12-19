/-
  T330 piece 1860. found/Pnp1860 -- the run depends only on the strings the program reads (route
  (a)-2, PNP_MAP note 91 progress 518, completeness step H9d1e25-7y): the windowed run irunW
  (Pnp1237) reads the input list only through the read instructions rdx k of the program. When two
  input lists agree on every string k that a read instruction of the program names (RdK), one step,
  the run and the block states St (Pnp1244) are the same on both (step_congr, run_congr, st_congr).
  So the true semantics of the simulated program can be fixed on an input list without the witness
  string, before the witness is built.

  RdK; step_congr, run_congr, st_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1244

namespace Found.Pnp1860

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (strAt IIns inthI)
open Found.Pnp1237 (outW iexecW istepW irunW)

/-- Two input lists agree on every string a read instruction of p names. -/
def RdK (p : List IIns) (xs xs' : List (List Bool)) : Prop :=
  forall n k i e z o, inthI p n = some (IIns.rdx k i e z o) -> forall j, strAt xs k j = strAt xs' k j

theorem step_congr (m : Nat) (p : List IIns) (xs xs' : List (List Bool)) (h : RdK p xs xs') (c : Cfg) :
    istepW m xs p c = istepW m xs' p c := by
  show iexecW m xs c (inthI p c.pc) = iexecW m xs' c (inthI p c.pc)
  cases e : inthI p c.pc with
  | none => rfl
  | some ins =>
    cases ins with
    | base b => rfl
    | rdx k i e1 z o =>
      have ho : outW m xs c.regs k i = outW m xs' c.regs k i := by
        show (match Found.Pnp1234.dp m (c.regs i) with
          | [] => strAt xs k (Found.Pnp774.binV (c.regs i))
          | _ :: _ => none) =
          (match Found.Pnp1234.dp m (c.regs i) with
          | [] => strAt xs' k (Found.Pnp774.binV (c.regs i))
          | _ :: _ => none)
        cases Found.Pnp1234.dp m (c.regs i) with
        | nil => exact h c.pc k i e1 z o e _
        | cons _ _ => rfl
      show (match outW m xs c.regs k i with
        | none => Cfg.mk e1 c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs) =
        (match outW m xs' c.regs k i with
        | none => Cfg.mk e1 c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs)
      rw [ho]

theorem run_congr (m : Nat) (p : List IIns) (xs xs' : List (List Bool)) (h : RdK p xs xs') :
    forall (t : Nat) (c : Cfg), irunW m xs p t c = irunW m xs' p t c
  | 0, _ => rfl
  | t + 1, c => by
    show irunW m xs p t (istepW m xs p c) = irunW m xs' p t (istepW m xs' p c)
    rw [step_congr m p xs xs' h c]
    exact run_congr m p xs xs' h t _

theorem st_congr (m : Nat) (p : List IIns) (b : Nat) (xs xs' : List (List Bool)) (h : RdK p xs xs') (c : Cfg) (j : Nat) :
    Found.Pnp1244.St m xs p b c j = Found.Pnp1244.St m xs' p b c j :=
  run_congr m p xs xs' h (b * j) c

end Found.Pnp1860

#print axioms Found.Pnp1860.step_congr
#print axioms Found.Pnp1860.run_congr
#print axioms Found.Pnp1860.st_congr
