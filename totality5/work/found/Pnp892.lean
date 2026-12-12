/-
  T330 piece 892. found/Pnp892 -- programs whose pc never leaves the code (route (a)-2, route R1:
  the loop of Pnp885 fetches an instruction at every pc, so the simulated programs are taken with
  every label inside the code and no push in the last place; then every next pc is again inside).

  InsOK L n ins: the labels of ins at place n are below L (and n + 1 < L for a push). Closed p:
  every instruction of p is InsOK |p| at its place. Below |p| there is an instruction (inthI_lt);
  for a closed program the next pc of a pc below |p| is below |p| (closed_next).
    * InsOK, Closed; inthI_lt, closed_next.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp786

namespace Found.Pnp892

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (nextPc)

def InsOK (L n : Nat) : IIns -> Prop
  | .base (.push _ _) => n + 1 < L
  | .base (.pop _ e z w) => e < L /\ z < L /\ w < L
  | .base (.jmp l) => l < L
  | .rdx _ _ e z w => e < L /\ z < L /\ w < L

def Closed (p : List IIns) : Prop :=
  forall n ins, inthI p n = some ins -> InsOK p.length n ins

theorem inthI_lt : forall (p : List IIns) (n : Nat), n < p.length -> Exists fun ins => inthI p n = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => ⟨i, rfl⟩
  | _ :: p, n + 1, h => inthI_lt p n (Nat.lt_of_succ_lt_succ h)

theorem closed_next (p : List IIns) (hc : Closed p) (pc : Nat) (o : Option Bool) (h : pc < p.length) :
    nextPc pc o (inthI p pc) < p.length := by
  obtain ⟨ins, hi⟩ := inthI_lt p pc h
  have ok := hc pc ins hi
  rw [hi]
  cases ins with
  | base bb =>
    cases bb with
    | push r b => exact ok
    | pop r e z w =>
      cases o with
      | none => exact ok.1
      | some b => cases b with
        | false => exact ok.2.1
        | true => exact ok.2.2
    | jmp l => exact ok
  | rdx k i e z w =>
    cases o with
    | none => exact ok.1
    | some b => cases b with
      | false => exact ok.2.1
      | true => exact ok.2.2

end Found.Pnp892

#print axioms Found.Pnp892.inthI_lt
#print axioms Found.Pnp892.closed_next
