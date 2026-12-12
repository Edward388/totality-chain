/-
  T330 piece 671. found/Pnp671 -- a block of b steps is a function of the program counter and the
  top b bits of every stack (route (a)-2: the block map of the PPST argument on the register
  machine).

  top b u and bot b u split a stack into its top b bits and the rest (top_bot), and either the top
  has b bits or nothing is below (top_len). blk p b c runs b steps on the tops alone. Then b steps
  of c are blk p b c with the bottoms put back under every register (block_run, from
  Pnp670.run_frame), and runs of q blocks compose (blocks_run, from Pnp20.run_add).
    * top, bot, tops, blk; top_bot, top_len, fr_tops, block_run, blocks_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp670

namespace Found.Pnp671

open Found.Pnp20 (Ins Cfg step run run_add)
open Found.Pnp670 (Fr run_frame)

/-- The top b bits of a stack. -/
def top : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | b + 1, x :: u => x :: top b u

/-- The stack below its top b bits. -/
def bot : Nat -> List Bool -> List Bool
  | 0, u => u
  | _ + 1, [] => []
  | b + 1, _ :: u => bot b u

/-- The configuration with only the top b bits of every register. -/
def tops (b : Nat) (c : Cfg) : Cfg := Cfg.mk c.pc (fun r => top b (c.regs r))

/-- b steps on the tops alone. -/
def blk (p : List Ins) (b : Nat) (c : Cfg) : Cfg := run p b (tops b c)

theorem top_bot : forall (b : Nat) (u : List Bool), top b u ++ bot b u = u
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | b + 1, x :: u => congrArg (List.cons x) (top_bot b u)

theorem top_len : forall (b : Nat) (u : List Bool), b <= (top b u).length \/ bot b u = []
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, [] => Or.inr rfl
  | b + 1, _ :: u => match top_len b u with
    | Or.inl q => Or.inl (Nat.succ_le_succ q)
    | Or.inr q => Or.inr q

theorem fr_tops (b : Nat) (c : Cfg) : Fr b (fun r => bot b (c.regs r)) c (tops b c) :=
  And.intro rfl (fun r => And.intro (top_bot b (c.regs r)).symm (top_len b (c.regs r)))

/-- b steps are the block map on the tops with the bottoms put back. -/
theorem block_run (p : List Ins) (b : Nat) (c : Cfg) :
    (run p b c).pc = (blk p b c).pc /\ forall r, (run p b c).regs r = (blk p b c).regs r ++ bot b (c.regs r) :=
  run_frame p (fun r => bot b (c.regs r)) b c (tops b c) (fr_tops b c)

/-- A run of q + 1 blocks is one block after q blocks. -/
theorem blocks_run (p : List Ins) (b q : Nat) (c : Cfg) : run p (b * q + b) c = run p b (run p (b * q) c) :=
  run_add p (b * q) b c

end Found.Pnp671

#print axioms Found.Pnp671.top_bot
#print axioms Found.Pnp671.top_len
#print axioms Found.Pnp671.fr_tops
#print axioms Found.Pnp671.block_run
#print axioms Found.Pnp671.blocks_run
