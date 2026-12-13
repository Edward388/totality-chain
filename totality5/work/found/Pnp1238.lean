/-
  T330 piece 1238. found/Pnp1238 -- the block map of the short-read machine (route (a)-2, step
  (viii), PNP_MAP note 91 progress 29: Pnp671 for the short-read machine of Pnp1237, with the block
  length b and the window s = b + m kept apart: blkW runs b steps on the top s bits of every
  register; b steps of a configuration are blkW with the bottoms below s put back (block_runW), and
  runs of blocks compose (irunW_add, blocks_runW)).

  topsW, blkW; irunW_add, block_runW, blocks_runW.
    * blkW; block_runW, blocks_runW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1237
import found.Pnp671

namespace Found.Pnp1238

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (top bot tops fr_tops)
open Found.Pnp1237 (istepW irunW run_frameW)

/-- b short-read steps on the top b + m bits alone. -/
def blkW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) : Cfg :=
  irunW m xs p b (tops (m + b) c)

theorem irunW_add (m : Nat) (xs : List (List Bool)) (p : List IIns) :
    forall (a b : Nat) (c : Cfg), irunW m xs p (a + b) c = irunW m xs p b (irunW m xs p a c)
  | 0, b, c => by rw [Nat.zero_add]; rfl
  | a + 1, b, c => by
    rw [Nat.add_right_comm]
    exact irunW_add m xs p a b (istepW m xs p c)

/-- b steps are the block map on the tops with the bottoms put back. -/
theorem block_runW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) :
    (irunW m xs p b c).pc = (blkW m xs p b c).pc /\
      forall r, (irunW m xs p b c).regs r = (blkW m xs p b c).regs r ++ bot (m + b) (c.regs r) :=
  run_frameW m xs p (fun r => bot (m + b) (c.regs r)) m b (Nat.le_refl m) c (tops (m + b) c) (fr_tops (m + b) c)

/-- A run of q + 1 blocks is one block after q blocks. -/
theorem blocks_runW (m : Nat) (xs : List (List Bool)) (p : List IIns) (b q : Nat) (c : Cfg) :
    irunW m xs p (b * q + b) c = irunW m xs p b (irunW m xs p (b * q) c) :=
  irunW_add m xs p (b * q) b c

end Found.Pnp1238

#print axioms Found.Pnp1238.irunW_add
#print axioms Found.Pnp1238.block_runW
#print axioms Found.Pnp1238.blocks_runW
