/-
  T330 piece 2301. found/Pnp2301 -- the true record of a run passes every register check (cell 3, (S0) attack (b),
  completeness).

  popObs is what the current instruction pops (none unless it is a pop), and trueTr p n c records the first n steps
  of the real run from c. Every register check stk accepts the true record (true_ok), the true record has length n
  (len_trueTr), and its counter path is the real one (true_replay). With Pnp2300.trace_sound: a record passes all
  register checks and replays to the halting counter exactly when the run does, so guessing the record and checking
  it register by register is a faithful nondeterministic simulation.
    * popObs, trueTr, pop_ok, true_one, true_ok, len_trueTr, true_replay.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2300

namespace Found.Pnp2301

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg nthI exec step run)
open Found.Pnp2281 (beq_self)
open Found.Pnp2300 (obs tl beqO beqO_self beq_eq nextPc replay stkStep stk one_step trace_sound)

/-- What the instruction pops. -/
def popObs : Option Ins -> (Nat -> List Bool) -> Option Bool
  | none, _ => none
  | some (.push _ _), _ => none
  | some (.pop r _ _ _), regs => obs (regs r)
  | some (.jmp _), _ => none

def trueTr (p : List Ins) : Nat -> Cfg -> List (Option Bool)
  | 0, _ => []
  | n + 1, c => popObs (nthI p c.pc) c.regs :: trueTr p n (step p c)

theorem pop_ok (regs : Nat -> List Bool) : forall (ins : Option Ins) (r : Nat),
    Not (stkStep r ins (regs r) (popObs ins regs) = none)
  | none, _, h => by cases h
  | some (.push r0 b), r, h => by
    have h' : (match Nat.beq r r0 with | true => some (b :: regs r) | false => some (regs r)) = none := h
    cases hb : Nat.beq r r0 with
    | true => rw [hb] at h'; cases h'
    | false => rw [hb] at h'; cases h'
  | some (.pop r0 e z o), r, h => by
    have h' : (match Nat.beq r r0 with
      | false => some (regs r)
      | true => match beqO (obs (regs r)) (obs (regs r0)) with | true => some (tl (regs r)) | false => none) = none := h
    cases hb : Nat.beq r r0 with
    | false => rw [hb] at h'; cases h'
    | true =>
      rw [hb, beq_eq r r0 hb, beqO_self] at h'
      cases h'
  | some (.jmp _), _, h => by cases h

theorem true_one (p : List Ins) (pc : Nat) (regs : Nat -> List Bool) :
    (exec (Cfg.mk pc regs) (nthI p pc)).pc = nextPc (nthI p pc) pc (popObs (nthI p pc) regs) /\
    forall r, stkStep r (nthI p pc) (regs r) (popObs (nthI p pc) regs) = some ((exec (Cfg.mk pc regs) (nthI p pc)).regs r) :=
  one_step p pc regs _ (fun r => pop_ok regs (nthI p pc) r)

theorem true_ok (p : List Ins) (r : Nat) : forall (n : Nat) (pc : Nat) (regs : Nat -> List Bool),
    stk p r pc (regs r) (trueTr p n (Cfg.mk pc regs)) = true
  | 0, _, _ => rfl
  | n + 1, pc, regs => by
    have ⟨hpc, hreg⟩ := true_one p pc regs
    show (match stkStep r (nthI p pc) (regs r) (popObs (nthI p pc) regs) with
      | none => false
      | some s' => stk p r (nextPc (nthI p pc) pc (popObs (nthI p pc) regs)) s'
          (trueTr p n (exec (Cfg.mk pc regs) (nthI p pc)))) = true
    rw [hreg r, <- hpc]
    cases hc : exec (Cfg.mk pc regs) (nthI p pc) with
    | mk pc' regs' => exact true_ok p r n pc' regs'

theorem len_trueTr (p : List Ins) : forall (n : Nat) (c : Cfg), (trueTr p n c).length = n
  | 0, _ => rfl
  | n + 1, c => congrArg Nat.succ (len_trueTr p n (step p c))

theorem true_replay (p : List Ins) (n pc : Nat) (regs : Nat -> List Bool) :
    replay p pc (trueTr p n (Cfg.mk pc regs)) = (run p n (Cfg.mk pc regs)).pc := by
  have h := trace_sound p (trueTr p n (Cfg.mk pc regs)) pc regs (fun r => true_ok p r n pc regs)
  rw [len_trueTr] at h
  exact h.symm

end Found.Pnp2301
#print axioms Found.Pnp2301.popObs
#print axioms Found.Pnp2301.trueTr
#print axioms Found.Pnp2301.pop_ok
#print axioms Found.Pnp2301.true_one
#print axioms Found.Pnp2301.true_ok
#print axioms Found.Pnp2301.len_trueTr
#print axioms Found.Pnp2301.true_replay
