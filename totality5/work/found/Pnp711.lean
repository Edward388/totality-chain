/-
  T330 piece 711. found/Pnp711 -- one block node from a reconstructed start (route (a)-2, step (iv):
  the local rule of a PPST node, stated on any configuration that agrees with the true start).

  Let d agree with the configuration at the start of block j on the pc, on every height and on every
  window cell (the cells at least height - b; in the PPST check these come from the source blocks,
  Pnp708.cell_src). Then after block j (node_step):
    * the pc is the pc of the block map of d;
    * the height of register r is the height of the block map of d plus |bot b (d.regs r)|;
    * cell |bot b (d.regs r)| + e is cell e of the block map of d.
  So the node's output (pc, heights and the rewritten cells) is computed from d alone.
    * bot_len_eq, node_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp710
import found.Pnp668

namespace Found.Pnp711

open Found.Pnp20 (Ins Cfg Eqv)
open Found.Pnp671 (bot blk block_run)
open Found.Pnp672 (cellB)
open Found.Pnp701 (St st_succ)
open Found.Pnp704 (out_hi)
open Found.Pnp710 (blk_eq)

/-- The part below the top b bits has a length fixed by the height. -/
theorem bot_len_eq : forall (b : Nat) (u v : List Bool), u.length = v.length -> (bot b u).length = (bot b v).length
  | 0, _, _, h => h
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => Nat.noConfusion h
  | _ + 1, _ :: _, [], h => Nat.noConfusion h
  | b + 1, _ :: u, _ :: v, h => bot_len_eq b u v (Nat.succ.inj h)

/-- The output of block j from any start that agrees with the true one on pc, heights and window. -/
theorem node_step (p : List Ins) (b : Nat) (c : Cfg) (j : Nat) (d : Cfg) (hpc : (St p b c j).pc = d.pc)
    (hl : forall r, ((St p b c j).regs r).length = (d.regs r).length)
    (hc : forall r i, i < ((St p b c j).regs r).length -> ((St p b c j).regs r).length <= i + b ->
      cellB ((St p b c j).regs r) i = cellB (d.regs r) i) :
    (St p b c (j + 1)).pc = (blk p b d).pc /\
    (forall r, ((St p b c (j + 1)).regs r).length = ((blk p b d).regs r).length + (bot b (d.regs r)).length) /\
    (forall r e, cellB ((St p b c (j + 1)).regs r) ((bot b (d.regs r)).length + e) = cellB ((blk p b d).regs r) e) := by
  have q := blk_eq p b (St p b c j) d hpc hl hc
  have hb := fun r => bot_len_eq b ((St p b c j).regs r) (d.regs r) (hl r)
  refine ⟨?_, ?_, ?_⟩
  · rw [st_succ, (block_run p b (St p b c j)).1]
    exact q.1
  · intro r
    rw [st_succ, (block_run p b (St p b c j)).2 r, Found.Pnp668.len_app, q.2 r, hb r]
  · intro r e
    rw [<- hb r, out_hi, q.2 r]

end Found.Pnp711

#print axioms Found.Pnp711.bot_len_eq
#print axioms Found.Pnp711.node_step
