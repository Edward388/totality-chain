/-
  T330 piece 2406. found/Pnp2406 -- locality of register programs (cell 3, step (S0')).

  regsLt R p: every push and pop of p names a register below R. Then (frame) a run of p leaves every register from R
  on as it was, and (agree) two runs of p from the same counter on register files that agree below R keep the same
  counter and still agree below R. len_grow: in n steps a register grows by at most n bits. runs_local: a run of p
  from x carries over to any x' that agrees with x below R; the counter path is the same, the registers below R are
  those of the first run, the registers from R on are those of x', and Inside carries over. These are the tools
  for calling the universal verifier U inside a larger program and cleaning up after it.
    * beq_true, beq_gt, insOk, regsLt, nth_ok, upd_far, step_frame, run_frame, AgreeLt, upd_agree, step_agree,
      run_agree, len_le_upd, step_len, run_len, runs_local, inside_local.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2405
import lib.Semi

namespace Found.Pnp2406

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg upd selR nthI popTo exec step run)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)

theorem beq_true : forall (i r : Nat), Nat.beq i r = true -> i = r
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | i + 1, r + 1, h => congrArg Nat.succ (beq_true i r h)

theorem beq_gt : forall (i r : Nat), r < i -> Nat.beq i r = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | i + 1, r + 1, h => beq_gt i r (Nat.lt_of_succ_lt_succ h)

def insOk (R : Nat) : Ins -> Bool
  | .push r _ => Nat.ble (r + 1) R
  | .pop r _ _ _ => Nat.ble (r + 1) R
  | .jmp _ => true

def regsLt (R : Nat) : List Ins -> Bool
  | [] => true
  | i :: p => insOk R i && regsLt R p

theorem nth_ok (R : Nat) : forall (p : List Ins) (pc : Nat) (ins : Ins), regsLt R p = true -> nthI p pc = some ins ->
    insOk R ins = true
  | [], _, _, _, h => by cases h
  | i :: _, 0, ins, hp, h => by
    have e : i = ins := Option.some.inj h
    rw [← e]
    exact Found.Pnp2367.and_l _ _ hp
  | _ :: p, pc + 1, ins, hp, h => nth_ok R p pc ins (Found.Pnp2367.and_r _ _ hp) h

theorem upd_far (x : Nat -> List Bool) (r i : Nat) (v : List Bool) (h : r < i) : upd x r v i = x i := by
  show selR (Nat.beq i r) v (x i) = x i
  rw [beq_gt i r h]
  rfl

theorem step_frame (R : Nat) (p : List Ins) (hp : regsLt R p = true) (c : Cfg) (i : Nat) (hi : R <= i) :
    (step p c).regs i = c.regs i := by
  cases c with
  | mk pc x =>
    show (exec (Cfg.mk pc x) (nthI p pc)).regs i = x i
    cases hn : nthI p pc with
    | none => rfl
    | some ins =>
      have ok := nth_ok R p pc ins hp hn
      cases ins with
      | push r b =>
        have hr : r < i := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le (r + 1) R ok) hi
        exact upd_far x r i _ hr
      | pop r e z o =>
        have hr : r < i := Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le (r + 1) R ok) hi
        show (popTo (Cfg.mk pc x) r e z o (x r)).regs i = x i
        cases x r with
        | nil => rfl
        | cons b t =>
          cases b with
          | false => exact upd_far x r i t hr
          | true => exact upd_far x r i t hr
      | jmp l => rfl

theorem run_frame (R : Nat) (p : List Ins) (hp : regsLt R p = true) (i : Nat) (hi : R <= i) :
    forall (n : Nat) (c : Cfg), (run p n c).regs i = c.regs i
  | 0, _ => rfl
  | n + 1, c => by
    show (run p n (step p c)).regs i = c.regs i
    rw [run_frame R p hp i hi n (step p c), step_frame R p hp c i hi]

def AgreeLt (R : Nat) (x y : Nat -> List Bool) : Prop := forall i, i < R -> x i = y i

theorem upd_agree (R : Nat) (x y : Nat -> List Bool) (h : AgreeLt R x y) (r : Nat) (v : List Bool) :
    AgreeLt R (upd x r v) (upd y r v) := by
  intro i hi
  show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) v (y i)
  rw [h i hi]

theorem step_agree (R : Nat) (p : List Ins) (hp : regsLt R p = true) (pc : Nat) (x y : Nat -> List Bool)
    (h : AgreeLt R x y) :
    (step p (Cfg.mk pc x)).pc = (step p (Cfg.mk pc y)).pc /\
      AgreeLt R (step p (Cfg.mk pc x)).regs (step p (Cfg.mk pc y)).regs := by
  show (exec (Cfg.mk pc x) (nthI p pc)).pc = (exec (Cfg.mk pc y) (nthI p pc)).pc /\
    AgreeLt R (exec (Cfg.mk pc x) (nthI p pc)).regs (exec (Cfg.mk pc y) (nthI p pc)).regs
  cases hn : nthI p pc with
  | none => exact And.intro rfl h
  | some ins =>
    have ok := nth_ok R p pc ins hp hn
    cases ins with
    | push r b =>
      have hr : r < R := Found.Pnp2367.ble_le (r + 1) R ok
      refine And.intro rfl ?_
      show AgreeLt R (upd x r (b :: x r)) (upd y r (b :: y r))
      rw [h r hr]
      exact upd_agree R x y h r _
    | pop r e z o =>
      have hr : r < R := Found.Pnp2367.ble_le (r + 1) R ok
      show (popTo (Cfg.mk pc x) r e z o (x r)).pc = (popTo (Cfg.mk pc y) r e z o (y r)).pc /\
        AgreeLt R (popTo (Cfg.mk pc x) r e z o (x r)).regs (popTo (Cfg.mk pc y) r e z o (y r)).regs
      rw [← h r hr]
      cases x r with
      | nil => exact And.intro rfl h
      | cons b t =>
        cases b with
        | false => exact And.intro rfl (upd_agree R x y h r t)
        | true => exact And.intro rfl (upd_agree R x y h r t)
    | jmp l => exact And.intro rfl h

theorem run_agree (R : Nat) (p : List Ins) (hp : regsLt R p = true) :
    forall (n : Nat) (pc : Nat) (x y : Nat -> List Bool), AgreeLt R x y ->
    (run p n (Cfg.mk pc x)).pc = (run p n (Cfg.mk pc y)).pc /\
      AgreeLt R (run p n (Cfg.mk pc x)).regs (run p n (Cfg.mk pc y)).regs
  | 0, _, _, _, h => And.intro rfl h
  | n + 1, pc, x, y, h => by
    have s := step_agree R p hp pc x y h
    show (run p n (step p (Cfg.mk pc x))).pc = (run p n (step p (Cfg.mk pc y))).pc /\
      AgreeLt R (run p n (step p (Cfg.mk pc x))).regs (run p n (step p (Cfg.mk pc y))).regs
    have ex : step p (Cfg.mk pc x) = Cfg.mk (step p (Cfg.mk pc x)).pc (step p (Cfg.mk pc x)).regs := rfl
    have ey : step p (Cfg.mk pc y) = Cfg.mk (step p (Cfg.mk pc y)).pc (step p (Cfg.mk pc y)).regs := rfl
    rw [ex, ey, ← s.1]
    exact run_agree R p hp n _ _ _ s.2

theorem len_le_upd (x : Nat -> List Bool) (r : Nat) (v : List Bool) (i m : Nat) (hv : v.length <= m)
    (hx : (x i).length <= m) : (upd x r v i).length <= m := by
  show (selR (Nat.beq i r) v (x i)).length <= m
  cases Nat.beq i r with
  | true => exact hv
  | false => exact hx

theorem step_len (p : List Ins) (c : Cfg) (i : Nat) : ((step p c).regs i).length <= (c.regs i).length + 1 := by
  cases c with
  | mk pc x =>
    show ((exec (Cfg.mk pc x) (nthI p pc)).regs i).length <= (x i).length + 1
    cases nthI p pc with
    | none => exact Nat.le_succ _
    | some ins =>
      cases ins with
      | push r b =>
        show (upd x r (b :: x r) i).length <= (x i).length + 1
        show (selR (Nat.beq i r) (b :: x r) (x i)).length <= (x i).length + 1
        cases hb : Nat.beq i r with
        | true =>
          have e : i = r := beq_true i r hb
          rw [e]
          exact Nat.le_refl _
        | false => exact Nat.le_succ _
      | pop r e z o =>
        show ((popTo (Cfg.mk pc x) r e z o (x r)).regs i).length <= (x i).length + 1
        cases hx : x r with
        | nil => exact Nat.le_succ _
        | cons b t =>
          have key : (upd x r t i).length <= (x i).length + 1 := by
            show (selR (Nat.beq i r) t (x i)).length <= (x i).length + 1
            cases hb : Nat.beq i r with
            | true =>
              have e : i = r := beq_true i r hb
              rw [e, hx]
              exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
            | false => exact Nat.le_succ _
          cases b with
          | false => exact key
          | true => exact key
      | jmp l => exact Nat.le_succ _

theorem run_len (p : List Ins) (i : Nat) : forall (n : Nat) (c : Cfg), ((run p n c).regs i).length <= (c.regs i).length + n
  | 0, _ => Nat.le_refl _
  | n + 1, c => by
    show ((run p n (step p c)).regs i).length <= (c.regs i).length + (n + 1)
    have a := run_len p i n (step p c)
    have b := Nat.add_le_add_right (step_len p c i) n
    have e : (c.regs i).length + 1 + n = (c.regs i).length + (n + 1) := by lib_nat
    rw [e] at b
    exact Nat.le_trans a b

theorem runs_local (R : Nat) (p : List Ins) (hp : regsLt R p = true) (N pc pc' : Nat) (x y x' : Nat -> List Bool)
    (hr : Runs p N pc x pc' y) (ha : AgreeLt R x x') :
    Runs p N pc x' pc' (run p N (Cfg.mk pc x')).regs /\ AgreeLt R y (run p N (Cfg.mk pc x')).regs /\
      (forall i, R <= i -> (run p N (Cfg.mk pc x')).regs i = x' i) := by
  have g := run_agree R p hp N pc x x' ha
  refine And.intro (And.intro ?_ (fun _ => rfl)) (And.intro ?_ ?_)
  · rw [← g.1]
    exact hr.1
  · intro i hi
    rw [← hr.2 i]
    exact g.2 i hi
  · intro i hi
    exact run_frame R p hp i hi N (Cfg.mk pc x')

theorem inside_local (R : Nat) (p : List Ins) (hp : regsLt R p = true) (N : Nat) (x x' : Nat -> List Bool)
    (ha : AgreeLt R x x') (hin : Inside p N (Cfg.mk 0 x)) : Inside p N (Cfg.mk 0 x') := by
  intro m hm
  rw [← (run_agree R p hp m 0 x x' ha).1]
  exact hin m hm

end Found.Pnp2406

#print axioms Found.Pnp2406.beq_true
#print axioms Found.Pnp2406.beq_gt
#print axioms Found.Pnp2406.nth_ok
#print axioms Found.Pnp2406.upd_far
#print axioms Found.Pnp2406.step_frame
#print axioms Found.Pnp2406.run_frame
#print axioms Found.Pnp2406.upd_agree
#print axioms Found.Pnp2406.step_agree
#print axioms Found.Pnp2406.run_agree
#print axioms Found.Pnp2406.len_le_upd
#print axioms Found.Pnp2406.step_len
#print axioms Found.Pnp2406.run_len
#print axioms Found.Pnp2406.runs_local
#print axioms Found.Pnp2406.inside_local
