/-
  T330 piece 392. found/Pnp392 -- the simulation invariant of rmTM and the push step (direction
  RM -> TM of P_RM = P_TM).

  Sim D R c pc regs: the state of c is the phase bq pc and, for every register r < R, tape r + 1
  holds the stack layout of regs r (Pnp388: the cells of rv (regs r)) with its head at
  |regs r|. One step of rmTM from such a configuration:
    * tape_step, head_step, q_step: the step in coordinates (tapes and heads 0..R);
    * lay_keep: a tape whose symbol is written back stays the same;
    * sim_push: if the instruction at pc is push r b (r < R), one Turing step gives
      Sim (pc + 1) (upd regs r (b :: regs r)), the register-machine step (Pnp20).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp390
import found.Pnp329
import found.Pnp118

namespace Found.Pnp392

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins nthI selR upd)
open Found.Pnp52 (rv)
open Found.Pnp386 (Mv MTM MC symAt symsL sel selN stepM mvH inpBit)
open Found.Pnp388 (oh Ph code cellB inp_bits inp_rv_cons beq_self')
open Found.Pnp390 (Out symN keepW stayM upW upM selL selM insB stepP isHn mOf rmTM step_rm symN_symsL)
open Found.Pnp329 (beq_eq)
open Found.Pnp118 (le_ble)

/-- Tape t with head h holds the stack l. -/
def LayS (t : Nat -> Nat -> Bool) (h : Nat) (l : List Bool) : Prop :=
  (forall j b, t j b = inpBit (rv l) j b) /\ h = l.length

def Sim (D : List Ins) (R : Nat) (c : MC) (pc : Nat) (regs : Nat -> List Bool) : Prop :=
  c.q = oh (mOf D) (code (.bq pc)) /\ forall r, r < R -> LayS (c.tapes (r + 1)) (c.heads (r + 1)) (regs r)

theorem tape_step (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : isHn p = false) (i : Nat) (hi : i <= R) (j b : Nat) :
    (stepM (rmTM D R) c).tapes i j b =
      sel (Nat.beq j (c.heads i)) (nthd ((stepP D (symsL (rmTM D R) c 0 (R + 1)) p).w i) b) (c.tapes i j b) := by
  rw [step_rm D R c p hp hq hh]
  show sel (Nat.ble i R && Nat.beq j (c.heads i)) _ _ = _
  rw [le_ble i R hi]
  rfl

theorem head_step (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : isHn p = false) (i : Nat) (hi : i <= R) :
    (stepM (rmTM D R) c).heads i = mvH ((stepP D (symsL (rmTM D R) c 0 (R + 1)) p).mv i) (c.heads i) := by
  rw [step_rm D R c p hp hq hh]
  show selN (Nat.ble i R) _ _ = _
  rw [le_ble i R hi]
  rfl

theorem q_step (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D)
    (hq : c.q = oh (mOf D) (code p)) (hh : isHn p = false) :
    (stepM (rmTM D R) c).q = oh (mOf D) (code (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).p) := by
  rw [step_rm D R c p hp hq hh]

/-- Writing back the symbol read keeps a stack tape. -/
theorem lay_keep (t : Nat -> Nat -> Bool) (h : Nat) (l : List Bool) (hl : LayS t h l) (j b : Nat) :
    sel (Nat.beq j h) (nthd (read (t h) 0 2) b) (t j b) = t j b := by
  cases e : Nat.beq j h with
  | false => rfl
  | true =>
    rw [beq_eq j h e]
    cases b with
    | zero => rfl
    | succ b =>
      cases b with
      | zero => rfl
      | succ b =>
        show false = t h (b + 2)
        rw [hl.1 h (b + 2), inp_bits]

theorem nthd_cell (x : Bool) : forall b : Nat, nthd [true, x] b = cellB x b
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem sym_reg (D : List Ins) (R : Nat) (c : MC) (r : Nat) (hr : r < R) :
    symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1) = read (c.tapes (r + 1) (c.heads (r + 1))) 0 2 := by
  rw [symN_symsL (rmTM D R) c (R + 1) 0 (r + 1) (Nat.succ_lt_succ hr), Nat.zero_add]
  rfl

theorem beq_succ (a b : Nat) : Nat.beq (a + 1) (b + 1) = Nat.beq a b := rfl

theorem upd_same' (regs : Nat -> List Bool) (r : Nat) (v : List Bool) : upd regs r v r = v := by
  show selR (Nat.beq r r) v (regs r) = v
  rw [beq_self']
  rfl

theorem upd_other' (regs : Nat -> List Bool) (r r' : Nat) (v : List Bool) (e : Nat.beq r' r = false) :
    upd regs r v r' = regs r' := by
  show selR (Nat.beq r' r) v (regs r') = regs r'
  rw [e]
  rfl

/-- One push. -/
theorem sim_push (D : List Ins) (R : Nat) (c : MC) (pc r : Nat) (b : Bool) (regs : Nat -> List Bool)
    (hpc : nthI D pc = some (.push r b)) (hr : r < R)
    (h0 : code (.bq pc) < mOf D) (hs : Sim D R c pc regs) :
    Sim D R (stepM (rmTM D R) c) (pc + 1) (upd regs r (b :: regs r)) := by
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.bq pc) =
      Out.mk (.bq (pc + 1)) (upW (keepW (symsL (rmTM D R) c 0 (R + 1))) (r + 1) [true, b])
        (upM stayM (r + 1) .rt) := by
    show insB pc _ (nthI D pc) = _
    rw [hpc]
    rfl
  refine And.intro ?_ ?_
  · rw [q_step D R c (.bq pc) h0 hs.1 rfl, hO]
  · intro r' hr'
    have hi : r' + 1 <= R := hr'
    have ⟨ht, hhd⟩ := hs.2 r' hr'
    cases e : Nat.beq r' r with
    | true =>
      have er : r' = r := beq_eq r' r e
      subst er
      rw [upd_same']
      refine And.intro ?_ ?_
      · intro j bit
        rw [tape_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hi j bit, hO]
        show sel (Nat.beq j (c.heads (r' + 1)))
          (nthd (selL (Nat.beq (r' + 1) (r' + 1)) [true, b] _) bit) (c.tapes (r' + 1) j bit) = _
        rw [beq_self' (r' + 1), ht j bit, hhd, inp_rv_cons]
        show sel _ (nthd [true, b] bit) _ = _
        rw [nthd_cell]
      · rw [head_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hi, hO]
        show mvH (selM (Nat.beq (r' + 1) (r' + 1)) Mv.rt _) (c.heads (r' + 1)) = _
        rw [beq_self' (r' + 1), hhd]
        rfl
    | false =>
      rw [upd_other' regs r r' _ e]
      refine And.intro ?_ ?_
      · intro j bit
        rw [tape_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hi j bit, hO]
        show sel (Nat.beq j (c.heads (r' + 1)))
          (nthd (selL (Nat.beq (r' + 1) (r + 1)) [true, b]
            (symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1))) bit) (c.tapes (r' + 1) j bit) = _
        rw [beq_succ, e]
        show sel _ (nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1)) bit) _ = _
        rw [sym_reg D R c r' hr', lay_keep _ _ _ (And.intro ht hhd) j bit, ht j bit]
      · rw [head_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hi, hO]
        show mvH (selM (Nat.beq (r' + 1) (r + 1)) Mv.rt Mv.st) (c.heads (r' + 1)) = _
        rw [beq_succ, e, hhd]
        rfl

end Found.Pnp392

#print axioms Found.Pnp392.tape_step
#print axioms Found.Pnp392.head_step
#print axioms Found.Pnp392.q_step
#print axioms Found.Pnp392.lay_keep
#print axioms Found.Pnp392.nthd_cell
#print axioms Found.Pnp392.sym_reg
#print axioms Found.Pnp392.beq_succ
#print axioms Found.Pnp392.upd_same'
#print axioms Found.Pnp392.upd_other'
#print axioms Found.Pnp392.sim_push
