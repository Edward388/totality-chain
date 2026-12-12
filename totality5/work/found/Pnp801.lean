/-
  T330 piece 801. found/Pnp801 -- one step of each plain instruction in an indexed program (route
  (a)-2, route R1: the one-step facts of Pnp70 for IRuns, so plain fragments are proved directly
  inside indexed programs).
    * irun1_push, irun1_jmp, irun1_pop_nil, irun1_pop_cons.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp799
import found.Pnp70

namespace Found.Pnp801

open Found.Pnp20 (Ins Cfg exec popTo upd)
open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns inthI iexec)
open Found.Pnp799 (IRuns)

theorem irun1_push (xs : List (List Bool)) (q : List IIns) (o r : Nat) (b : Bool)
    (h : inthI q o = some (.base (.push r b))) (x : Nat -> List Bool) :
    IRuns xs q 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (iexec xs (Cfg.mk o x) (inthI q o)).pc = o + 1 /\ forall i, (iexec xs (Cfg.mk o x) (inthI q o)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem irun1_jmp (xs : List (List Bool)) (q : List IIns) (o l : Nat) (h : inthI q o = some (.base (.jmp l)))
    (x : Nat -> List Bool) : IRuns xs q 1 o x l x := by
  show (iexec xs (Cfg.mk o x) (inthI q o)).pc = l /\ forall i, (iexec xs (Cfg.mk o x) (inthI q o)).regs i = x i
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem irun1_pop_nil (xs : List (List Bool)) (q : List IIns) (o r e z w : Nat)
    (h : inthI q o = some (.base (.pop r e z w))) (x : Nat -> List Bool) (hx : x r = []) : IRuns xs q 1 o x e x := by
  show (iexec xs (Cfg.mk o x) (inthI q o)).pc = e /\ forall i, (iexec xs (Cfg.mk o x) (inthI q o)).regs i = x i
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = e /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = x i
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

theorem irun1_pop_cons (xs : List (List Bool)) (q : List IIns) (o r e z w : Nat)
    (h : inthI q o = some (.base (.pop r e z w))) (x : Nat -> List Bool) (b : Bool) (t : List Bool)
    (hx : x r = b :: t) : IRuns xs q 1 o x (bsel b w z) (upd x r t) := by
  show (iexec xs (Cfg.mk o x) (inthI q o)).pc = _ /\ forall i, (iexec xs (Cfg.mk o x) (inthI q o)).regs i = _
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = _ /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = _
  rw [hx]
  cases b with
  | false => exact And.intro rfl (fun _ => rfl)
  | true => exact And.intro rfl (fun _ => rfl)

end Found.Pnp801

#print axioms Found.Pnp801.irun1_push
#print axioms Found.Pnp801.irun1_jmp
#print axioms Found.Pnp801.irun1_pop_nil
#print axioms Found.Pnp801.irun1_pop_cons
