/-
  T330 piece 2304. found/Pnp2304 -- the register check of a run as a one-stack check (cell 3, (S1')).

  opOf r ins o is what an instruction does to register r (push, pop with the recorded outcome, or nothing), and
  opsOf p r pc t lists these operations along the record t. The register check of Pnp2300 is the one-stack check
  of Pnp2303 on this list (stk_run1), so by Pnp2303.stack_local it is the local height check together with the
  per-level automata (stk_local).
    * opOf, opsOf, len_opsOf, stk_run1, stk_local.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2303

namespace Found.Pnp2304

set_option autoImplicit false

open Found.Pnp20 (Ins nthI)
open Found.Pnp2300 (obs tl beqO nextPc stkStep stk)
open Found.Pnp2303 (Op run1 ann hOK chkL nthO revB stack_local)

def opOf (r : Nat) : Option Ins -> Option Bool -> Op
  | none, _ => .sk
  | some (.push r0 b), _ => match Nat.beq r r0 with
    | true => .psh b
    | false => .sk
  | some (.pop r0 _ _ _), o => match Nat.beq r r0 with
    | true => .pp o
    | false => .sk
  | some (.jmp _), _ => .sk

def opsOf (p : List Ins) (r : Nat) : Nat -> List (Option Bool) -> List Op
  | _, [] => []
  | pc, o :: t => opOf r (nthI p pc) o :: opsOf p r (nextPc (nthI p pc) pc o) t

theorem len_opsOf (p : List Ins) (r : Nat) : forall (pc : Nat) (t : List (Option Bool)), (opsOf p r pc t).length = t.length
  | _, [] => rfl
  | _, _ :: t => congrArg Nat.succ (len_opsOf p r _ t)

theorem stk_run1 (p : List Ins) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool),
    stk p r pc s t = run1 s (opsOf p r pc t)
  | [], _, _ => rfl
  | o :: t, pc, s => by
    have ih := fun s' => stk_run1 p r t (nextPc (nthI p pc) pc o) s'
    show (match stkStep r (nthI p pc) s o with
      | none => false
      | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) =
      run1 s (opOf r (nthI p pc) o :: opsOf p r (nextPc (nthI p pc) pc o) t)
    generalize nextPc (nthI p pc) pc o = q at ih
    generalize nthI p pc = ins
    cases ins with
    | none => exact ih s
    | some i =>
      cases i with
      | jmp _ => exact ih s
      | push r0 b =>
        show (match (match Nat.beq r r0 with | true => some (b :: s) | false => some s) with
          | none => false
          | some s' => stk p r q s' t) =
          run1 s ((match Nat.beq r r0 with | true => Op.psh b | false => Op.sk) :: opsOf p r q t)
        cases Nat.beq r r0 with
        | true => exact ih (b :: s)
        | false => exact ih s
      | pop r0 e z oo =>
        show (match (match Nat.beq r r0 with
            | false => some s
            | true => match beqO (obs s) o with | true => some (tl s) | false => none) with
          | none => false
          | some s' => stk p r q s' t) =
          run1 s ((match Nat.beq r r0 with | true => Op.pp o | false => Op.sk) :: opsOf p r q t)
        cases Nat.beq r r0 with
        | false => exact ih s
        | true =>
          show (match (match beqO (obs s) o with | true => some (tl s) | false => none) with
            | none => false
            | some s' => stk p r q s' t) =
            (match beqO (obs s) o with | true => run1 (tl s) (opsOf p r q t) | false => false)
          cases beqO (obs s) o with
          | true => exact ih (tl s)
          | false => rfl

/-- The register check is the local height check and the per-level automata. -/
theorem stk_local (p : List Ins) (r pc : Nat) (s : List Bool) (t : List (Option Bool)) :
    Iff (stk p r pc s t = true)
      (hOK (ann s.length (opsOf p r pc t)) = true /\
        forall l, chkL l (nthO (revB s) l) (ann s.length (opsOf p r pc t)) = true) := by
  rw [stk_run1]
  exact stack_local _ s

end Found.Pnp2304
#print axioms Found.Pnp2304.opOf
#print axioms Found.Pnp2304.opsOf
#print axioms Found.Pnp2304.len_opsOf
#print axioms Found.Pnp2304.stk_run1
#print axioms Found.Pnp2304.stk_local
