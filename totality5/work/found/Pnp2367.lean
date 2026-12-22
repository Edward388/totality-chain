/-
  T330 piece 2367. found/Pnp2367 -- a closed program reaches its end inside the program (cell 3, step (S0')).

  The decision property DecRMT (Pnp2290) asks for a run that ends at pc |P| and stays on instructions before
  (Inside, Pnp68). insB / closedB n P: every jump target of P is at most n (a Boolean check, so a concrete program is
  checked by evaluation). step_le: in a program closed at |P| one step from a pc below |P| stays at most |P|.
  first_hit: from pc <= |P|, a run that is at |P| after N steps was at |P| first after some N' <= N steps, with the
  same registers and every earlier pc on an instruction. runs_inside: the form for DecRMT.
    * insB, closedB, ble_le, and_l, and_r, nth_closed, step_le, first_hit, runs_inside.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2366
import found.Pnp2302
import found.Pnp68

namespace Found.Pnp2367

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg nthI step run exec popTo)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp2302 (run_halt)
open Found.Pnp2359 (nth_some)

def insB (n : Nat) : Ins -> Bool
  | .push _ _ => true
  | .pop _ e z o => Nat.ble e n && (Nat.ble z n && Nat.ble o n)
  | .jmp l => Nat.ble l n

def closedB (n : Nat) : List Ins -> Bool
  | [] => true
  | i :: P => insB n i && closedB n P

theorem ble_le : forall (a b : Nat), Nat.ble a b = true -> a <= b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem and_l : forall (a b : Bool), (a && b) = true -> a = true
  | true, _, _ => rfl
  | false, _, h => by cases h

theorem and_r : forall (a b : Bool), (a && b) = true -> b = true
  | true, _, h => h
  | false, _, h => by cases h

theorem nth_closed (n : Nat) : forall (P : List Ins) (i : Nat) (ins : Ins), closedB n P = true ->
    nthI P i = some ins -> insB n ins = true
  | [], _, _, _, h => by cases h
  | j :: P, 0, ins, hc, h => by
    have e : j = ins := Option.some.inj h
    rw [<- e]
    exact and_l _ _ hc
  | _ :: P, i + 1, ins, hc, h => nth_closed n P i ins (and_r _ _ hc) h

theorem step_le (P : List Ins) (hc : closedB P.length P = true) (c : Cfg) (h : c.pc < P.length) :
    (step P c).pc <= P.length := by
  cases nth_some P c.pc h with
  | intro ins hi =>
  have hb := nth_closed P.length P c.pc ins hc hi
  show (exec c (nthI P c.pc)).pc <= P.length
  rw [hi]
  cases ins with
  | push r b => exact Nat.succ_le_of_lt h
  | pop r e z o =>
    show (popTo c r e z o (c.regs r)).pc <= P.length
    have he := ble_le _ _ (and_l _ _ hb)
    have hz := ble_le _ _ (and_l _ _ (and_r _ _ hb))
    have ho := ble_le _ _ (and_r _ _ (and_r _ _ hb))
    cases c.regs r with
    | nil => exact he
    | cons b t =>
      cases b with
      | false => exact hz
      | true => exact ho
  | jmp l => exact ble_le _ _ hb

theorem first_hit (P : List Ins) (hc : closedB P.length P = true) : forall (N : Nat) (c : Cfg), c.pc <= P.length ->
    (run P N c).pc = P.length -> Exists fun N' => N' <= N /\ (run P N' c).pc = P.length /\
      (forall i, (run P N' c).regs i = (run P N c).regs i) /\ Inside P N' c
  | 0, c, _, h => Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro h (And.intro (fun _ => rfl)
      (fun m hm => absurd hm (Nat.not_lt_zero m)))))
  | N + 1, c, hpc, h => by
    cases Nat.lt_or_eq_of_le hpc with
    | inr he =>
      cases c with
      | mk pc regs =>
      have e : pc = P.length := he
      subst e
      refine Exists.intro 0 (And.intro (Nat.zero_le _) (And.intro rfl (And.intro ?_ (fun m hm => absurd hm (Nat.not_lt_zero m)))))
      intro i
      rw [run_halt P regs (N + 1)]
      rfl
    | inl hl =>
      cases first_hit P hc N (step P c) (step_le P hc c hl) h with
      | intro N' hN' =>
      refine Exists.intro (N' + 1) (And.intro (Nat.succ_le_succ hN'.1) (And.intro hN'.2.1 (And.intro hN'.2.2.1 ?_)))
      intro m hm
      cases m with
      | zero => exact nth_some P c.pc hl
      | succ m => exact hN'.2.2.2 m (Nat.lt_of_succ_lt_succ hm)

theorem runs_inside (P : List Ins) (hc : closedB P.length P = true) (N : Nat) (x y : Nat -> List Bool)
    (h : Runs P N 0 x P.length y) : Exists fun N' => N' <= N /\ Runs P N' 0 x P.length y /\ Inside P N' (Cfg.mk 0 x) :=
  match first_hit P hc N (Cfg.mk 0 x) (Nat.zero_le _) h.1 with
  | Exists.intro N' q => Exists.intro N' (And.intro q.1 (And.intro (And.intro q.2.1 (fun i => (q.2.2.1 i).trans (h.2 i)))
      q.2.2.2))

end Found.Pnp2367
#print axioms Found.Pnp2367.insB
#print axioms Found.Pnp2367.closedB
#print axioms Found.Pnp2367.ble_le
#print axioms Found.Pnp2367.and_l
#print axioms Found.Pnp2367.and_r
#print axioms Found.Pnp2367.nth_closed
#print axioms Found.Pnp2367.step_le
#print axioms Found.Pnp2367.first_hit
#print axioms Found.Pnp2367.runs_inside
