/-
  T330 piece 2300. found/Pnp2300 -- checking a run of a register program register by register (cell 3, (S0)
  attack (b): the record of a run checked in time linear in its length).

  A record of a run is the list of what every step popped (none for an empty register or a non-pop step, some b for
  a popped bit b). The program and the record alone fix the counter path (replay). For each register r, stk replays
  only register r along that path from its initial content, pushing what is pushed on r and checking that every pop
  of r sees exactly the recorded outcome. If every register passes its check, the real run of length |t| ends at the
  counter that the record predicts, and its registers are those of the per-register replays (trace_sound, from the
  one-step lemma one_step). So a nondeterministic verifier can guess the record and check it one register at a
  time, with no universal simulation of the whole configuration.
    * obs, tl, beqO, beqO_eq, beqO_self, beq_eq, nextPc, replay, stkStep, stk, one_step, trace_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20
import found.Pnp2281

namespace Found.Pnp2300

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run)
open Found.Pnp2281 (beq_self)

/-- What a pop of s sees. -/
def obs : List Bool -> Option Bool
  | [] => none
  | b :: _ => some b

def tl : List Bool -> List Bool
  | [] => []
  | _ :: t => t

def beqO : Option Bool -> Option Bool -> Bool
  | none, none => true
  | none, some _ => false
  | some _, none => false
  | some true, some true => true
  | some true, some false => false
  | some false, some true => false
  | some false, some false => true

theorem beqO_eq : forall (u v : Option Bool), beqO u v = true -> u = v
  | none, none, _ => rfl
  | none, some _, h => Bool.noConfusion h
  | some _, none, h => Bool.noConfusion h
  | some true, some true, _ => rfl
  | some true, some false, h => Bool.noConfusion h
  | some false, some true, h => Bool.noConfusion h
  | some false, some false, _ => rfl

theorem beqO_self : forall u : Option Bool, beqO u u = true
  | none => rfl
  | some true => rfl
  | some false => rfl

theorem beq_eq : forall (a b : Nat), Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

/-- The next counter given the instruction and the recorded outcome. -/
def nextPc : Option Ins -> Nat -> Option Bool -> Nat
  | none, pc, _ => pc
  | some (.push _ _), pc, _ => pc + 1
  | some (.pop _ e _ _), _, none => e
  | some (.pop _ _ z _), _, some false => z
  | some (.pop _ _ _ o), _, some true => o
  | some (.jmp l), _, _ => l

/-- The counter path fixed by a record. -/
def replay (p : List Ins) : Nat -> List (Option Bool) -> Nat
  | pc, [] => pc
  | pc, o :: t => replay p (nextPc (nthI p pc) pc o) t

/-- One step of register r alone; none when a pop of r does not see the recorded outcome. -/
def stkStep (r : Nat) : Option Ins -> List Bool -> Option Bool -> Option (List Bool)
  | none, s, _ => some s
  | some (.push r0 b), s, _ => match Nat.beq r r0 with
    | true => some (b :: s)
    | false => some s
  | some (.pop r0 _ _ _), s, o => match Nat.beq r r0 with
    | false => some s
    | true => match beqO (obs s) o with
      | true => some (tl s)
      | false => none
  | some (.jmp _), s, _ => some s

/-- The check of register r along a record. -/
def stk (p : List Ins) (r : Nat) : Nat -> List Bool -> List (Option Bool) -> Bool
  | _, _, [] => true
  | pc, s, o :: t => match stkStep r (nthI p pc) s o with
    | none => false
    | some s' => stk p r (nextPc (nthI p pc) pc o) s' t

theorem one_step (p : List Ins) (pc : Nat) (regs : Nat -> List Bool) (o : Option Bool)
    (h : forall r, Not (stkStep r (nthI p pc) (regs r) o = none)) :
    (exec (Cfg.mk pc regs) (nthI p pc)).pc = nextPc (nthI p pc) pc o /\
    forall r, stkStep r (nthI p pc) (regs r) o = some ((exec (Cfg.mk pc regs) (nthI p pc)).regs r) := by
  generalize nthI p pc = ins at h
  cases ins with
  | none => exact And.intro rfl (fun _ => rfl)
  | some i =>
    cases i with
    | jmp l => exact And.intro rfl (fun _ => rfl)
    | push r0 b =>
      refine And.intro rfl (fun r => ?_)
      show stkStep r (some (.push r0 b)) (regs r) o = some (selR (Nat.beq r r0) (b :: regs r0) (regs r))
      cases hb : Nat.beq r r0 with
      | true =>
        have e : r = r0 := beq_eq r r0 hb
        subst e
        show (match Nat.beq r r with | true => some (b :: regs r) | false => some (regs r)) = some (b :: regs r)
        rw [hb]
      | false =>
        show (match Nat.beq r r0 with | true => some (b :: regs r) | false => some (regs r)) = some (regs r)
        rw [hb]
    | pop r0 e z oo =>
      have h0 := h r0
      have hm : beqO (obs (regs r0)) o = true := by
        cases hq : beqO (obs (regs r0)) o with
        | true => rfl
        | false =>
          exact absurd (show stkStep r0 (some (.pop r0 e z oo)) (regs r0) o = none by
            show (match Nat.beq r0 r0 with
              | false => some (regs r0)
              | true => match beqO (obs (regs r0)) o with | true => some (tl (regs r0)) | false => none) = none
            rw [beq_self r0, hq]) h0
      have ho : obs (regs r0) = o := beqO_eq _ _ hm
      subst ho
      show (popTo (Cfg.mk pc regs) r0 e z oo (regs r0)).pc = nextPc (some (.pop r0 e z oo)) pc (obs (regs r0)) /\
        forall r, stkStep r (some (.pop r0 e z oo)) (regs r) (obs (regs r0)) =
          some ((popTo (Cfg.mk pc regs) r0 e z oo (regs r0)).regs r)
      have gen : forall r, Nat.beq r r0 = true -> regs r = regs r0 := fun r hb => by
        rw [beq_eq r r0 hb]
      cases hr : regs r0 with
      | nil =>
        refine And.intro rfl (fun r => ?_)
        show (match Nat.beq r r0 with
          | false => some (regs r)
          | true => match beqO (obs (regs r)) (obs []) with | true => some (tl (regs r)) | false => none) = some (regs r)
        cases hb : Nat.beq r r0 with
        | false => rfl
        | true =>
          have e1 : regs r = [] := (gen r hb).trans hr
          rw [e1]
          rfl
      | cons b t =>
        have hpc : (popTo (Cfg.mk pc regs) r0 e z oo (b :: t)).pc = nextPc (some (.pop r0 e z oo)) pc (obs (b :: t)) := by
          cases b with
          | false => rfl
          | true => rfl
        have hreg : (popTo (Cfg.mk pc regs) r0 e z oo (b :: t)).regs = upd regs r0 t := by
          cases b with
          | false => rfl
          | true => rfl
        refine And.intro hpc (fun r => ?_)
        rw [hreg]
        show (match Nat.beq r r0 with
          | false => some (regs r)
          | true => match beqO (obs (regs r)) (obs (b :: t)) with | true => some (tl (regs r)) | false => none) =
          some (selR (Nat.beq r r0) t (regs r))
        cases hb : Nat.beq r r0 with
        | false => rfl
        | true =>
          have e1 : regs r = b :: t := (gen r hb).trans hr
          rw [e1, beqO_self]
          rfl

/-- If every register passes its check, the real run follows the record. -/
theorem trace_sound (p : List Ins) : forall (t : List (Option Bool)) (pc : Nat) (regs : Nat -> List Bool),
    (forall r, stk p r pc (regs r) t = true) -> (run p t.length (Cfg.mk pc regs)).pc = replay p pc t
  | [], _, _, _ => rfl
  | o :: t, pc, regs, h => by
    have hn : forall r, Not (stkStep r (nthI p pc) (regs r) o = none) := fun r e => by
      have hr := h r
      have hr' : (match stkStep r (nthI p pc) (regs r) o with
        | none => false
        | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true := hr
      rw [e] at hr'
      exact Bool.noConfusion hr'
    have ⟨hpc, hreg⟩ := one_step p pc regs o hn
    have hrest : forall r, stk p r (exec (Cfg.mk pc regs) (nthI p pc)).pc
        ((exec (Cfg.mk pc regs) (nthI p pc)).regs r) t = true := fun r => by
      have hr := h r
      have hr' : (match stkStep r (nthI p pc) (regs r) o with
        | none => false
        | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true := hr
      rw [hreg r] at hr'
      rw [hpc]
      exact hr'
    show (run p t.length (exec (Cfg.mk pc regs) (nthI p pc))).pc = replay p (nextPc (nthI p pc) pc o) t
    rw [<- hpc]
    cases hc : exec (Cfg.mk pc regs) (nthI p pc) with
    | mk pc' regs' =>
      rw [hc] at hrest
      exact trace_sound p t pc' regs' hrest

end Found.Pnp2300
#print axioms Found.Pnp2300.obs
#print axioms Found.Pnp2300.tl
#print axioms Found.Pnp2300.beqO
#print axioms Found.Pnp2300.beqO_eq
#print axioms Found.Pnp2300.beqO_self
#print axioms Found.Pnp2300.beq_eq
#print axioms Found.Pnp2300.nextPc
#print axioms Found.Pnp2300.replay
#print axioms Found.Pnp2300.stkStep
#print axioms Found.Pnp2300.stk
#print axioms Found.Pnp2300.one_step
#print axioms Found.Pnp2300.trace_sound
