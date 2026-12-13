/-
  T330 piece 1309. found/Pnp1309 -- runs of the short-read machine between named configurations
  (route (a)-2, step (viii), PNP_MAP note 91 progress 43: IRW m xs q n o x o' y says that n steps
  of the short-read machine from pc o and registers x reach pc o' with registers y (pointwise, as
  Pnp799.IRuns for the indexed machine); runs compose (irw_seq), and one push, jump, pop or read is
  one step (irw_push, irw_jmp, irw_pop_nil, irw_pop_cons, irw_rdx; a read goes to the branch that the
  short read outW selects)).

  IRW; irw_seq, irw_push, irw_jmp, irw_pop_nil, irw_pop_cons, irw_rdx.
    * IRW; irw_seq, irw_push, irw_pop_cons, irw_rdx.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1262
import found.Pnp801

namespace Found.Pnp1309

open Found.Pnp20 (Ins Cfg Eqv upd popTo exec)
open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (bsel3)
open Found.Pnp70 (bsel)
open Found.Pnp1237 (outW iexecW istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1262 (run_eqv)

def IRW (m : Nat) (xs : List (List Bool)) (q : List IIns) (n o : Nat) (x : Nat -> List Bool) (o' : Nat)
    (y : Nat -> List Bool) : Prop :=
  (irunW m xs q n (Cfg.mk o x)).pc = o' /\ forall i, (irunW m xs q n (Cfg.mk o x)).regs i = y i

theorem irw_seq (m : Nat) (xs : List (List Bool)) (q : List IIns) (n1 n2 o1 o2 o3 : Nat) (x y z : Nat -> List Bool)
    (h1 : IRW m xs q n1 o1 x o2 y) (h2 : IRW m xs q n2 o2 y o3 z) : IRW m xs q (n1 + n2) o1 x o3 z := by
  have e : Eqv (irunW m xs q n1 (Cfg.mk o1 x)) (Cfg.mk o2 y) := And.intro h1.1 h1.2
  have e2 := run_eqv m xs q n2 _ _ e
  show (irunW m xs q (n1 + n2) (Cfg.mk o1 x)).pc = o3 /\ forall i, (irunW m xs q (n1 + n2) (Cfg.mk o1 x)).regs i = z i
  rw [irunW_add]
  exact And.intro (e2.1.trans h2.1) (fun i => (e2.2 i).trans (h2.2 i))

theorem irw_push (m : Nat) (xs : List (List Bool)) (q : List IIns) (o r : Nat) (b : Bool)
    (h : inthI q o = some (.base (.push r b))) (x : Nat -> List Bool) :
    IRW m xs q 1 o x (o + 1) (upd x r (b :: x r)) := by
  show (iexecW m xs (Cfg.mk o x) (inthI q o)).pc = o + 1 /\ forall i, (iexecW m xs (Cfg.mk o x) (inthI q o)).regs i = _
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem irw_jmp (m : Nat) (xs : List (List Bool)) (q : List IIns) (o l : Nat) (h : inthI q o = some (.base (.jmp l)))
    (x : Nat -> List Bool) : IRW m xs q 1 o x l x := by
  show (iexecW m xs (Cfg.mk o x) (inthI q o)).pc = l /\ forall i, (iexecW m xs (Cfg.mk o x) (inthI q o)).regs i = x i
  rw [h]
  exact And.intro rfl (fun _ => rfl)

theorem irw_pop_nil (m : Nat) (xs : List (List Bool)) (q : List IIns) (o r e z w : Nat)
    (h : inthI q o = some (.base (.pop r e z w))) (x : Nat -> List Bool) (hx : x r = []) : IRW m xs q 1 o x e x := by
  show (iexecW m xs (Cfg.mk o x) (inthI q o)).pc = e /\ forall i, (iexecW m xs (Cfg.mk o x) (inthI q o)).regs i = x i
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = e /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = x i
  rw [hx]
  exact And.intro rfl (fun _ => rfl)

theorem irw_pop_cons (m : Nat) (xs : List (List Bool)) (q : List IIns) (o r e z w : Nat)
    (h : inthI q o = some (.base (.pop r e z w))) (x : Nat -> List Bool) (b : Bool) (t : List Bool)
    (hx : x r = b :: t) : IRW m xs q 1 o x (bsel b w z) (upd x r t) := by
  show (iexecW m xs (Cfg.mk o x) (inthI q o)).pc = _ /\ forall i, (iexecW m xs (Cfg.mk o x) (inthI q o)).regs i = _
  rw [h]
  show (popTo (Cfg.mk o x) r e z w (x r)).pc = _ /\ forall i, (popTo (Cfg.mk o x) r e z w (x r)).regs i = _
  rw [hx]
  cases b with
  | false => exact And.intro rfl (fun _ => rfl)
  | true => exact And.intro rfl (fun _ => rfl)

theorem irw_rdx (m : Nat) (xs : List (List Bool)) (q : List IIns) (o0 k i e z o : Nat)
    (h : inthI q o0 = some (.rdx k i e z o)) (x : Nat -> List Bool) :
    IRW m xs q 1 o0 x (bsel3 (outW m xs x k i) e z o) x := by
  show (iexecW m xs (Cfg.mk o0 x) (inthI q o0)).pc = _ /\ forall j, (iexecW m xs (Cfg.mk o0 x) (inthI q o0)).regs j = x j
  rw [h]
  show (match outW m xs x k i with
    | none => Cfg.mk e x
    | some false => Cfg.mk z x
    | some true => Cfg.mk o x).pc = bsel3 (outW m xs x k i) e z o /\ forall j, (match outW m xs x k i with
    | none => Cfg.mk e x
    | some false => Cfg.mk z x
    | some true => Cfg.mk o x).regs j = x j
  cases outW m xs x k i with
  | none => exact And.intro rfl (fun _ => rfl)
  | some b => cases b with
    | false => exact And.intro rfl (fun _ => rfl)
    | true => exact And.intro rfl (fun _ => rfl)

end Found.Pnp1309

#print axioms Found.Pnp1309.irw_seq
#print axioms Found.Pnp1309.irw_push
#print axioms Found.Pnp1309.irw_jmp
#print axioms Found.Pnp1309.irw_pop_nil
#print axioms Found.Pnp1309.irw_pop_cons
#print axioms Found.Pnp1309.irw_rdx
