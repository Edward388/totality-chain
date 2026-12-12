/-
  T330 piece 402. found/Pnp402 -- program trees: register-machine code made of pushes, popping
  branches and jumps, laid out at any address (direction TM -> RM of P_RM = P_TM).

  A program tree is jmpTo a, push r b t, or pop r e z o (pop register r: empty -> e, bit 0 -> z,
  bit 1 -> o). comp t p lays it out at address p with absolute targets. Its meaning is computed
  directly on the registers: tgT (the jump target reached), rgT (the registers then), stT (the
  number of steps). Proved: a program holding comp t p at p (Sub) runs from p in stT t x steps to
  tgT t x with registers rgT t x, staying on its instructions (tree_run).
    * PT, size, comp, brT, tgT, rgT, stT, Sub;
    * comp_len, nthI_app_lt, nthI_app_add, sub_cons, sub_app, tree_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp68

namespace Found.Pnp402

open Found.Pnp20 (Ins Cfg nthI upd step run)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)

inductive PT where
  | jmpTo : Nat -> PT
  | push : Nat -> Bool -> PT -> PT
  | pop : Nat -> PT -> PT -> PT -> PT

def size : PT -> Nat
  | .jmpTo _ => 1
  | .push _ _ t => size t + 1
  | .pop _ e z o => size e + size z + size o + 1

def comp : PT -> Nat -> List Ins
  | .jmpTo a, _ => [Ins.jmp a]
  | .push r b t, p => Ins.push r b :: comp t (p + 1)
  | .pop r e z o, p => Ins.pop r (p + 1) (p + 1 + size e) (p + 1 + size e + size z) ::
      (comp e (p + 1) ++ (comp z (p + 1 + size e) ++ comp o (p + 1 + size e + size z)))

def brT {α : Type} : List Bool -> α -> (List Bool -> α) -> (List Bool -> α) -> α
  | [], a, _, _ => a
  | false :: l, _, f, _ => f l
  | true :: l, _, _, g => g l

def tgT : PT -> (Nat -> List Bool) -> Nat
  | .jmpTo a, _ => a
  | .push r b t, x => tgT t (upd x r (b :: x r))
  | .pop r e z o, x => brT (x r) (tgT e x) (fun l => tgT z (upd x r l)) (fun l => tgT o (upd x r l))

def rgT : PT -> (Nat -> List Bool) -> (Nat -> List Bool)
  | .jmpTo _, x => x
  | .push r b t, x => rgT t (upd x r (b :: x r))
  | .pop r e z o, x => brT (x r) (rgT e x) (fun l => rgT z (upd x r l)) (fun l => rgT o (upd x r l))

def stT : PT -> (Nat -> List Bool) -> Nat
  | .jmpTo _, _ => 1
  | .push r b t, x => stT t (upd x r (b :: x r)) + 1
  | .pop r e z o, x => brT (x r) (stT e x) (fun l => stT z (upd x r l)) (fun l => stT o (upd x r l)) + 1

/-- The code c sits at address p of prog. -/
def Sub (prog : List Ins) (p : Nat) (c : List Ins) : Prop :=
  forall i ins, nthI c i = some ins -> nthI prog (p + i) = some ins

theorem len_app' : forall (A B : List Ins), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => (congrArg Nat.succ (len_app' A B)).trans (Nat.succ_add A.length B.length).symm

theorem comp_len : forall (t : PT) (p : Nat), (comp t p).length = size t
  | .jmpTo _, _ => rfl
  | .push _ _ t, p => congrArg Nat.succ (comp_len t (p + 1))
  | .pop _ e z o, p => by
    show (comp e (p + 1) ++ (comp z (p + 1 + size e) ++ comp o (p + 1 + size e + size z))).length + 1 = _
    rw [len_app', len_app', comp_len e, comp_len z, comp_len o, ← Nat.add_assoc (size e) (size z) (size o)]
    rfl

theorem nthI_app_lt : forall (A B : List Ins) (i : Nat), i < A.length -> nthI (A ++ B) i = nthI A i
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthI_app_lt A B i (Nat.lt_of_succ_lt_succ h)

theorem nthI_app_add : forall (A B : List Ins) (k : Nat), nthI (A ++ B) (A.length + k) = nthI B k
  | [], B, k => by
    show nthI B (0 + k) = nthI B k
    rw [Nat.zero_add]
  | _ :: A, B, k => by
    show nthI (_ :: (A ++ B)) (Nat.succ A.length + k) = nthI B k
    rw [Nat.succ_add]
    exact nthI_app_add A B k

theorem nthI_some_lt : forall (A : List Ins) (i : Nat) (ins : Ins), nthI A i = some ins -> i < A.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: A, i + 1, ins, h => Nat.succ_lt_succ (nthI_some_lt A i ins h)

theorem sub_cons (prog : List Ins) (p : Nat) (ins : Ins) (l : List Ins) (h : Sub prog p (ins :: l)) :
    nthI prog p = some ins /\ Sub prog (p + 1) l := by
  refine And.intro (h 0 ins rfl) ?_
  intro i ins' hi
  have e : p + 1 + i = p + (i + 1) := Nat.add_right_comm p 1 i
  rw [e]
  exact h (i + 1) ins' hi

theorem sub_app (prog : List Ins) (p : Nat) (A B : List Ins) (h : Sub prog p (A ++ B)) :
    Sub prog p A /\ Sub prog (p + A.length) B := by
  refine And.intro ?_ ?_
  · intro i ins hi
    have hl := nthI_some_lt A i ins hi
    rw [← nthI_app_lt A B i hl] at hi
    exact h i ins hi
  · intro i ins hi
    rw [← nthI_app_add A B i] at hi
    rw [Nat.add_assoc]
    exact h _ ins hi

/-- A laid-out program tree runs as its meaning says. -/
theorem tree_run (prog : List Ins) : forall (t : PT) (p : Nat) (x : Nat -> List Bool), Sub prog p (comp t p) ->
    Runs prog (stT t x) p x (tgT t x) (rgT t x) /\ Inside prog (stT t x) (Cfg.mk p x)
  | .jmpTo a, p, x, h => by
    have hp : nthI prog p = some (Ins.jmp a) := (sub_cons prog p _ [] h).1
    have hs : step prog (Cfg.mk p x) = Cfg.mk a x := by
      show Found.Pnp20.exec (Cfg.mk p x) (nthI prog p) = _
      rw [hp]
      rfl
    refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
    · show (run prog 0 (step prog (Cfg.mk p x))).pc = a
      rw [hs]
      rfl
    · show (run prog 0 (step prog (Cfg.mk p x))).regs i = x i
      rw [hs]
      rfl
    · intro m hm
      cases m with
      | zero => exact ⟨_, hp⟩
      | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ hm))
  | .push r b t, p, x, h => by
    have ⟨hp, hsub⟩ := sub_cons prog p _ _ h
    have hs : step prog (Cfg.mk p x) = Cfg.mk (p + 1) (upd x r (b :: x r)) := by
      show Found.Pnp20.exec (Cfg.mk p x) (nthI prog p) = _
      rw [hp]
      rfl
    have ⟨⟨h1, h2⟩, h3⟩ := tree_run prog t (p + 1) (upd x r (b :: x r)) hsub
    refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
    · show (run prog (stT t (upd x r (b :: x r))) (step prog (Cfg.mk p x))).pc = _
      rw [hs]
      exact h1
    · show (run prog (stT t (upd x r (b :: x r))) (step prog (Cfg.mk p x))).regs i = _
      rw [hs]
      exact h2 i
    · intro m hm
      cases m with
      | zero => exact ⟨_, hp⟩
      | succ m =>
        show Exists fun ins => nthI prog (run prog m (step prog (Cfg.mk p x))).pc = some ins
        rw [hs]
        exact h3 m (Nat.lt_of_succ_lt_succ hm)
  | .pop r e z o, p, x, h => by
    have ⟨hp, hsub⟩ := sub_cons prog p _ _ h
    have ⟨he, hzo⟩ := sub_app prog (p + 1) _ _ hsub
    have ⟨hz, ho⟩ := sub_app prog _ _ _ hzo
    rw [comp_len] at hz
    rw [comp_len, comp_len] at ho
    have hs : step prog (Cfg.mk p x) =
        Found.Pnp20.popTo (Cfg.mk p x) r (p + 1) (p + 1 + size e) (p + 1 + size e + size z) (x r) := by
      show Found.Pnp20.exec (Cfg.mk p x) (nthI prog p) = _
      rw [hp]
      rfl
    have key : forall (t' : PT) (p' : Nat) (y : Nat -> List Bool),
        step prog (Cfg.mk p x) = Cfg.mk p' y ->
        (Runs prog (stT t' y) p' y (tgT t' y) (rgT t' y) /\ Inside prog (stT t' y) (Cfg.mk p' y)) ->
        Runs prog (stT t' y + 1) p x (tgT t' y) (rgT t' y) /\ Inside prog (stT t' y + 1) (Cfg.mk p x) := by
      intro t' p' y hst ih
      have ⟨⟨h1, h2⟩, h3⟩ := ih
      refine ⟨⟨?_, fun i => ?_⟩, ?_⟩
      · show (run prog (stT t' y) (step prog (Cfg.mk p x))).pc = _
        rw [hst]
        exact h1
      · show (run prog (stT t' y) (step prog (Cfg.mk p x))).regs i = _
        rw [hst]
        exact h2 i
      · intro m hm
        cases m with
        | zero => exact ⟨_, hp⟩
        | succ m =>
          show Exists fun ins => nthI prog (run prog m (step prog (Cfg.mk p x))).pc = some ins
          rw [hst]
          exact h3 m (Nat.lt_of_succ_lt_succ hm)
    show Runs prog (brT (x r) (stT e x) (fun l => stT z (upd x r l)) (fun l => stT o (upd x r l)) + 1) p x
        (brT (x r) (tgT e x) (fun l => tgT z (upd x r l)) (fun l => tgT o (upd x r l)))
        (brT (x r) (rgT e x) (fun l => rgT z (upd x r l)) (fun l => rgT o (upd x r l))) /\
      Inside prog (brT (x r) (stT e x) (fun l => stT z (upd x r l)) (fun l => stT o (upd x r l)) + 1) (Cfg.mk p x)
    cases hx : x r with
    | nil =>
      rw [hx] at hs
      exact key e (p + 1) x hs (tree_run prog e (p + 1) x he)
    | cons bit l =>
      cases bit with
      | false =>
        rw [hx] at hs
        exact key z _ (upd x r l) hs (tree_run prog z _ (upd x r l) hz)
      | true =>
        rw [hx] at hs
        exact key o _ (upd x r l) hs (tree_run prog o _ (upd x r l) ho)

end Found.Pnp402

#print axioms Found.Pnp402.len_app'
#print axioms Found.Pnp402.comp_len
#print axioms Found.Pnp402.nthI_app_lt
#print axioms Found.Pnp402.nthI_app_add
#print axioms Found.Pnp402.nthI_some_lt
#print axioms Found.Pnp402.sub_cons
#print axioms Found.Pnp402.sub_app
#print axioms Found.Pnp402.tree_run
