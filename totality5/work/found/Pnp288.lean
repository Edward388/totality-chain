/-
  T330 piece 288. found/Pnp288 -- shifting a multi-track machine run by one cell (route W,
  step W4c (2)).

  The track machine of a register program starts and ends at cell 0, while the Cook--Levin
  tableau of Pnp44 keeps the head on cells p + 1. A configuration d is the shift of c when its
  head is one cell further right, its state is the same, and its cell j + 1 holds cell j of c.
  One step keeps the shift unless c moves left from cell 0 (shift_step); so does a run in which
  that never happens (shift_run). Cell 0 of d is never written while the head is on cells >= 1.
    * ShiftR, LeftOK, sym_shift, shift_step, shift_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp44

namespace Found.Pnp288

open Found.Pnp1 (read)
open Found.Pnp10 (read_ext_k)
open Found.Pnp12 (sel selN)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun)

variable (M : TMk)

/-- d is c shifted one cell to the right. -/
def ShiftR (c d : TCk) : Prop :=
  d.pos = c.pos + 1 /\ d.q = c.q /\ forall j i, d.tape (j + 1) i = c.tape j i

/-- The step from c does not move left from cell 0. -/
def LeftOK (c : TCk) : Prop :=
  M.right c.q (symAt M c.tape c.pos) = true \/ Exists fun p => c.pos = p + 1

theorem sym_shift (c d : TCk) (h : ShiftR c d) : symAt M d.tape d.pos = symAt M c.tape c.pos := by
  show read (d.tape d.pos) 0 (M.k + 1) = read (c.tape c.pos) 0 (M.k + 1)
  rw [h.1]
  exact read_ext_k _ _ _ (fun i _ => h.2.2 c.pos i)

theorem shift_step (c d : TCk) (h : ShiftR c d) (hl : LeftOK M c) : ShiftR (tmStep M c) (tmStep M d) := by
  have hs := sym_shift M c d h
  refine And.intro ?_ (And.intro ?_ ?_)
  · show selN (M.right d.q (symAt M d.tape d.pos)) (d.pos + 1) (d.pos - 1) =
      selN (M.right c.q (symAt M c.tape c.pos)) (c.pos + 1) (c.pos - 1) + 1
    rw [hs, h.2.1, h.1]
    cases hr : M.right c.q (symAt M c.tape c.pos) with
    | true => rfl
    | false =>
      cases hl with
      | inl h1 => rw [hr] at h1; exact Bool.noConfusion h1
      | inr h2 =>
        have ⟨p, hp⟩ := h2
        rw [hp]
        rfl
  · show M.next d.q (symAt M d.tape d.pos) = M.next c.q (symAt M c.tape c.pos)
    rw [hs, h.2.1]
  · intro j i
    show sel (Nat.beq (j + 1) d.pos) (Found.Pnp7.nthd (M.write d.q (symAt M d.tape d.pos)) i) (d.tape (j + 1) i) =
      sel (Nat.beq j c.pos) (Found.Pnp7.nthd (M.write c.q (symAt M c.tape c.pos)) i) (c.tape j i)
    rw [hs, h.2.1, h.1, h.2.2 j i]
    rfl

theorem shift_run (c d : TCk) (h : ShiftR c d) :
    forall t, (forall s, s < t -> LeftOK M (tmRun M s c)) -> ShiftR (tmRun M t c) (tmRun M t d)
  | 0, _ => h
  | t + 1, hl => shift_step M _ _ (shift_run c d h t (fun s hs => hl s (Nat.lt_succ_of_lt hs)))
      (hl t (Nat.lt_succ_self t))

end Found.Pnp288

#print axioms Found.Pnp288.sym_shift
#print axioms Found.Pnp288.shift_step
#print axioms Found.Pnp288.shift_run
