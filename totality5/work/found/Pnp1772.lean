/-
  T330 piece 1772. found/Pnp1772 -- the delay tail (route (a)-2, PNP_MAP note 91 progress 423,
  completeness step H7-c/H7-d): to make block 0 of the simulation a fixed block, the simulated program
  P gets a tail appended (no address moves): a self loop at |P| (the halted state of P, where P has no
  instruction and the configuration stays) and a delay of n jumps at |P| + 1, ..., the last one to 0
  (dlyP). Started at pc |P| + 1 with any registers, n >= 1 steps of the tail end at pc 0 with the same
  registers (dly_run): the start configuration of P. On every configuration with pc <= |P| the new
  program steps as P (step_dly), and if P is closed (its targets stay at most |P|, Pnp1516) so do all
  runs (run_dly).

  dlyL, dlyP, inthI_lt, inthI_len, inthI_end, dly_run, step_dly, run_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1516

namespace Found.Pnp1772

set_option autoImplicit false

open Found.Pnp20 (Cfg Ins)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1516 (ClosedP)

/-- n jumps placed at a: each to the next place, the last to 0. -/
def dlyL (a : Nat) : Nat -> List IIns
  | 0 => []
  | n + 1 => match n with
    | 0 => [IIns.base (Ins.jmp 0)]
    | m + 1 => IIns.base (Ins.jmp (a + 1)) :: dlyL (a + 1) (m + 1)

/-- P with the self loop at |P| and a delay of n jumps at |P| + 1. -/
def dlyP (P : List IIns) (n : Nat) : List IIns :=
  P ++ (IIns.base (Ins.jmp P.length) :: dlyL (P.length + 1) n)

theorem inthI_lt : forall (A B : List IIns) (i : Nat), i < A.length -> inthI (A ++ B) i = inthI A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => inthI_lt A B i (Nat.lt_of_succ_lt_succ h)

theorem inthI_len : forall (A B : List IIns) (i : Nat), inthI (A ++ B) (A.length + i) = inthI B i
  | [], B, i => by
    show inthI B (0 + i) = inthI B i
    rw [Nat.zero_add]
  | x :: A, B, i => by
    show inthI (x :: (A ++ B)) (A.length + 1 + i) = inthI B i
    rw [Nat.add_right_comm A.length 1 i]
    exact inthI_len A B i

theorem inthI_end : forall (A : List IIns), inthI A A.length = none
  | [] => rfl
  | _ :: A => inthI_end A

theorem dly_run (mw : Nat) (xw : List (List Bool)) (P : List IIns) :
    forall (n a : Nat) (regs : Nat -> List Bool),
      (forall i, inthI P (a + i) = inthI (dlyL a (n + 1)) i) ->
      irunW mw xw P (n + 1) (Cfg.mk a regs) = Cfg.mk 0 regs
  | 0, a, regs, h => by
    show istepW mw xw P (Cfg.mk a regs) = Cfg.mk 0 regs
    show Found.Pnp1237.iexecW mw xw (Cfg.mk a regs) (inthI P a) = Cfg.mk 0 regs
    rw [show inthI P a = inthI (dlyL a 1) 0 from h 0]
    rfl
  | n + 1, a, regs, h => by
    show irunW mw xw P (n + 1) (istepW mw xw P (Cfg.mk a regs)) = Cfg.mk 0 regs
    have e : istepW mw xw P (Cfg.mk a regs) = Cfg.mk (a + 1) regs := by
      show Found.Pnp1237.iexecW mw xw (Cfg.mk a regs) (inthI P a) = Cfg.mk (a + 1) regs
      rw [show inthI P a = inthI (dlyL a (n + 2)) 0 from h 0]
      rfl
    rw [e]
    exact dly_run mw xw P n (a + 1) regs (fun i => by
      rw [Nat.add_right_comm a 1 i]
      exact h (i + 1))

theorem step_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (n : Nat) (c : Cfg)
    (hc : c.pc <= P.length) : istepW mw xw (dlyP P n) c = istepW mw xw P c := by
  cases Nat.lt_or_eq_of_le hc with
  | inl hl =>
    show Found.Pnp1237.iexecW mw xw c (inthI (dlyP P n) c.pc) = Found.Pnp1237.iexecW mw xw c (inthI P c.pc)
    rw [show inthI (dlyP P n) c.pc = inthI P c.pc from inthI_lt P _ c.pc hl]
  | inr he =>
    show Found.Pnp1237.iexecW mw xw c (inthI (dlyP P n) c.pc) = Found.Pnp1237.iexecW mw xw c (inthI P c.pc)
    have e1 : inthI (dlyP P n) c.pc = some (IIns.base (Ins.jmp P.length)) := by
      rw [he, show P.length = P.length + 0 from rfl]
      exact inthI_len P _ 0
    have e2 : inthI P c.pc = none := by
      rw [he]
      exact inthI_end P
    rw [e1, e2]
    show Cfg.mk P.length c.regs = c
    rw [<- he]

theorem run_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (hP : ClosedP P) (n : Nat) :
    forall (t : Nat) (c : Cfg), c.pc <= P.length -> irunW mw xw (dlyP P n) t c = irunW mw xw P t c
  | 0, _, _ => rfl
  | t + 1, c, hc => by
    show irunW mw xw (dlyP P n) t (istepW mw xw (dlyP P n) c) = irunW mw xw P t (istepW mw xw P c)
    rw [step_dly mw xw P n c hc]
    exact run_dly mw xw P hP n t _ (Found.Pnp1516.step_le mw xw P hP c hc)

end Found.Pnp1772

#print axioms Found.Pnp1772.inthI_lt
#print axioms Found.Pnp1772.inthI_len
#print axioms Found.Pnp1772.inthI_end
#print axioms Found.Pnp1772.dly_run
#print axioms Found.Pnp1772.step_dly
#print axioms Found.Pnp1772.run_dly
