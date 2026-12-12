/-
  T330 piece 706. found/Pnp706 -- shifting the tape of a multi-track machine by one cell (route (a)-3,
  step (a3-2): the local machine needs the head off cell 0).

  The track machines of register programs (Pnp56) start and stop at the home cell 0, while the
  local machine simulation (Pnp44.simulate) needs the head at a cell p + 1. ShR c d says that d is c
  with one cell put in front: the head one cell to the right, the same state, and cell j + 1 of d is
  cell j of c. If the machine never moves left on cell 0, one step keeps ShR (shift_step), and so do
  t steps (shift_run): the run from the shifted start is the shifted run.
    * ShR; sym_sh, shift_step, shift_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp44
import found.Pnp314

namespace Found.Pnp706

open Found.Pnp43 (TMk Tape symAt tapeN posN qN)
open Found.Pnp44 (TCk tmStep tmRun)

/-- d is c with one cell in front. -/
def ShR (c d : TCk) : Prop :=
  d.pos = c.pos + 1 /\ d.q = c.q /\ forall j i, d.tape (j + 1) i = c.tape j i

theorem sym_sh (M : TMk) (c d : TCk) (h : ShR c d) : symAt M d.tape d.pos = symAt M c.tape c.pos := by
  show Found.Pnp1.read (d.tape d.pos) 0 (M.k + 1) = Found.Pnp1.read (c.tape c.pos) 0 (M.k + 1)
  rw [h.1]
  exact Found.Pnp314.read_congr _ _ (fun i => h.2.2 c.pos i) 0 (M.k + 1)

/-- One step keeps the shift, when the machine does not move left on cell 0. -/
theorem shift_step (M : TMk) (c d : TCk) (h : ShR c d)
    (hl : c.pos = 0 -> M.right c.q (symAt M c.tape c.pos) = true) : ShR (tmStep M c) (tmStep M d) := by
  have hs := sym_sh M c d h
  refine ⟨?_, ?_, ?_⟩
  · show Found.Pnp12.selN (M.right d.q (symAt M d.tape d.pos)) (d.pos + 1) (d.pos - 1) =
      Found.Pnp12.selN (M.right c.q (symAt M c.tape c.pos)) (c.pos + 1) (c.pos - 1) + 1
    rw [hs, h.2.1, h.1]
    cases e : M.right c.q (symAt M c.tape c.pos) with
    | true => rfl
    | false =>
      cases hp : c.pos with
      | zero => rw [hl hp] at e; exact Bool.noConfusion e
      | succ p => rfl
  · show M.next d.q (symAt M d.tape d.pos) = M.next c.q (symAt M c.tape c.pos)
    rw [hs, h.2.1]
  · intro j i
    show Found.Pnp12.sel (Nat.beq (j + 1) d.pos) (Found.Pnp7.nthd (M.write d.q (symAt M d.tape d.pos)) i) (d.tape (j + 1) i) =
      Found.Pnp12.sel (Nat.beq j c.pos) (Found.Pnp7.nthd (M.write c.q (symAt M c.tape c.pos)) i) (c.tape j i)
    rw [hs, h.2.1, h.1, h.2.2 j i]
    rfl

/-- t steps keep the shift. -/
theorem shift_run (M : TMk) (c d : TCk) (h : ShR c d) (T : Nat)
    (hl : forall t, t < T -> (tmRun M t c).pos = 0 -> M.right (tmRun M t c).q (symAt M (tmRun M t c).tape (tmRun M t c).pos) = true) :
    forall t, t <= T -> ShR (tmRun M t c) (tmRun M t d)
  | 0, _ => h
  | t + 1, ht => shift_step M _ _ (shift_run M c d h T hl t (Nat.le_of_succ_le ht)) (hl t ht)

end Found.Pnp706

#print axioms Found.Pnp706.sym_sh
#print axioms Found.Pnp706.shift_step
#print axioms Found.Pnp706.shift_run
