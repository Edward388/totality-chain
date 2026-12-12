/-
  T330 piece 394. found/Pnp394 -- pop and jump on rmTM (direction RM -> TM of P_RM = P_TM).

  A pop r e z o takes two Turing steps. The first (phase bq pc) moves the head of tape r + 1 one
  cell left (SimQ: the head is now on the top cell, or stays at cell 0 for the empty stack). The
  second (phase qq pc) reads that cell: blank -> phase bq e and nothing changes; (true, x) -> the
  cell is erased and the phase is bq o for x = true, bq z for x = false. This is exactly the
  register-machine step Pnp20.popTo. A jump is one Turing step.
    * keep_cells, SimQ, sim_pop1, sim_pop2, sim_jmp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp392

namespace Found.Pnp394

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins Cfg nthI selR upd step popTo)
open Found.Pnp52 (rv rv_len)
open Found.Pnp386 (Mv MC symsL sel selN stepM mvH inpBit)
open Found.Pnp388 (oh Ph code cellB inp_high inp_bits inp_rv_cons inp_rv_top beq_self')
open Found.Pnp390 (Out symN nbS btS keepW stayM upW upM selL selM selO insB insQ stepP mOf rmTM)
open Found.Pnp392 (LayS Sim tape_step head_step q_step sym_reg beq_succ upd_same' upd_other')
open Found.Pnp329 (beq_eq)

/-- Writing back the symbol read keeps a tape that holds a layout (any head). -/
theorem keep_cells (t : Nat -> Nat -> Bool) (L : List Bool) (ht : forall j b, t j b = inpBit L j b)
    (h j b : Nat) : sel (Nat.beq j h) (nthd (read (t h) 0 2) b) (t j b) = t j b := by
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
        rw [ht h (b + 2), inp_bits]

/-- Between the two steps of a pop of register r. -/
def SimQ (D : List Ins) (R : Nat) (c : MC) (pc r : Nat) (regs : Nat -> List Bool) : Prop :=
  c.q = oh (mOf D) (code (.qq pc)) /\
  (forall r', r' < R -> forall j b, c.tapes (r' + 1) j b = inpBit (rv (regs r')) j b) /\
  (forall r', r' < R -> Nat.beq r' r = false -> c.heads (r' + 1) = (regs r').length) /\
  c.heads (r + 1) = mvH .lt (regs r).length

theorem sim_pop1 (D : List Ins) (R : Nat) (c : MC) (pc r e z o : Nat) (regs : Nat -> List Bool)
    (hpc : nthI D pc = some (.pop r e z o)) (hr : r < R)
    (h0 : code (.bq pc) < mOf D) (hs : Sim D R c pc regs) :
    SimQ D R (stepM (rmTM D R) c) pc r regs := by
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.bq pc) =
      Out.mk (.qq pc) (keepW (symsL (rmTM D R) c 0 (R + 1))) (upM stayM (r + 1) .lt) := by
    show insB pc _ (nthI D pc) = _
    rw [hpc]
    rfl
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · rw [q_step D R c (.bq pc) h0 hs.1 rfl, hO]
  · intro r' hr' j bit
    have ⟨ht, hhd⟩ := hs.2 r' hr'
    rw [tape_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hr' j bit, hO]
    show sel _ (nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1)) bit) _ = _
    rw [sym_reg D R c r' hr', keep_cells _ _ ht _ j bit, ht j bit]
  · intro r' hr' e'
    have ⟨_, hhd⟩ := hs.2 r' hr'
    rw [head_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hr', hO]
    show mvH (selM (Nat.beq (r' + 1) (r + 1)) Mv.lt Mv.st) (c.heads (r' + 1)) = _
    rw [beq_succ, e', hhd]
    rfl
  · have ⟨_, hhd⟩ := hs.2 r hr
    rw [head_step D R c (.bq pc) h0 hs.1 rfl (r + 1) hr, hO]
    show mvH (selM (Nat.beq (r + 1) (r + 1)) Mv.lt Mv.st) (c.heads (r + 1)) = _
    rw [beq_self' (r + 1), hhd]
    rfl

theorem mvH_lt_succ (n : Nat) : mvH .lt (n + 1) = n := rfl

theorem sim_pop2 (D : List Ins) (R : Nat) (c : MC) (pc r e z o : Nat) (regs : Nat -> List Bool)
    (hpc : nthI D pc = some (.pop r e z o)) (hr : r < R)
    (h0 : code (.qq pc) < mOf D) (hs : SimQ D R c pc r regs) :
    Sim D R (stepM (rmTM D R) c) (step D (Cfg.mk pc regs)).pc (step D (Cfg.mk pc regs)).regs := by
  have ⟨hq, ht, hho, hhr⟩ := hs
  have hst : step D (Cfg.mk pc regs) = popTo (Cfg.mk pc regs) r e z o (regs r) := by
    show Found.Pnp20.exec (Cfg.mk pc regs) (nthI D pc) = _
    rw [hpc]
    rfl
  have hsym : symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1) = read (c.tapes (r + 1) (c.heads (r + 1))) 0 2 :=
    sym_reg D R c r hr
  have keepOther : forall (O : Out) (hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.qq pc) = O)
      (hw : forall r', r' < R -> Nat.beq r' r = false -> O.w (r' + 1) = symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1))
      (hm : forall r', r' < R -> O.mv (r' + 1) = Mv.st) (r' : Nat) (hr' : r' < R) (e' : Nat.beq r' r = false),
      LayS ((stepM (rmTM D R) c).tapes (r' + 1)) ((stepM (rmTM D R) c).heads (r' + 1)) (regs r') := by
    intro O hO hw hm r' hr' e'
    refine And.intro ?_ ?_
    · intro j bit
      rw [tape_step D R c (.qq pc) h0 hq rfl (r' + 1) hr' j bit, hO, hw r' hr' e', sym_reg D R c r' hr',
        keep_cells _ _ (ht r' hr') _ j bit, ht r' hr' j bit]
    · rw [head_step D R c (.qq pc) h0 hq rfl (r' + 1) hr', hO, hm r' hr', hho r' hr' e']
      rfl
  cases hreg : regs r with
  | nil =>
    have hh0 : c.heads (r + 1) = 0 := by rw [hhr, hreg]; rfl
    have hnb : nbS (symsL (rmTM D R) c 0 (R + 1)) (r + 1) = false := by
      show nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1)) 0 = false
      rw [hsym, hh0]
      show c.tapes (r + 1) 0 0 = false
      rw [ht r hr 0 0, hreg]
      rfl
    have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.qq pc) =
        Out.mk (.bq e) (keepW (symsL (rmTM D R) c 0 (R + 1))) stayM := by
      show insQ pc _ (nthI D pc) = _
      rw [hpc]
      show selO (nbS (symsL (rmTM D R) c 0 (R + 1)) (r + 1)) _ _ = _
      rw [hnb]
      rfl
    rw [hst, hreg]
    show Sim D R (stepM (rmTM D R) c) e regs
    refine And.intro ?_ ?_
    · rw [q_step D R c (.qq pc) h0 hq rfl, hO]
    · intro r' hr'
      cases e' : Nat.beq r' r with
      | false => exact keepOther _ hO (fun _ _ _ => rfl) (fun _ _ => rfl) r' hr' e'
      | true =>
        have er : r' = r := beq_eq r' r e'
        subst er
        rw [hreg]
        refine And.intro ?_ ?_
        · intro j bit
          rw [tape_step D R c (.qq pc) h0 hq rfl (r' + 1) hr' j bit, hO]
          show sel _ (nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1)) bit) _ = _
          rw [hsym, keep_cells _ _ (ht r' hr') _ j bit, ht r' hr' j bit, hreg]
        · rw [head_step D R c (.qq pc) h0 hq rfl (r' + 1) hr', hO, hh0]
          rfl
  | cons x t =>
    have hht : c.heads (r + 1) = t.length := by rw [hhr, hreg]; rfl
    have hcell : forall bit, c.tapes (r + 1) t.length bit = cellB x bit := by
      intro bit
      rw [ht r hr t.length bit, hreg, inp_rv_top]
    have hnb : nbS (symsL (rmTM D R) c 0 (R + 1)) (r + 1) = true := by
      show nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1)) 0 = true
      rw [hsym, hht]
      show c.tapes (r + 1) t.length 0 = true
      rw [hcell 0]
      rfl
    have hbt : btS (symsL (rmTM D R) c 0 (R + 1)) (r + 1) = x := by
      show nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r + 1)) 1 = x
      rw [hsym, hht]
      show c.tapes (r + 1) t.length 1 = x
      rw [hcell 1]
      rfl
    have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.qq pc) =
        Out.mk (.bq (selN x o z)) (upW (keepW (symsL (rmTM D R) c 0 (R + 1))) (r + 1) []) stayM := by
      show insQ pc _ (nthI D pc) = _
      rw [hpc]
      show selO (nbS (symsL (rmTM D R) c 0 (R + 1)) (r + 1))
        (Out.mk (.bq (selN (btS (symsL (rmTM D R) c 0 (R + 1)) (r + 1)) o z)) _ stayM) _ = _
      rw [hnb, hbt]
      rfl
    have hres : popTo (Cfg.mk pc regs) r e z o (x :: t) = Cfg.mk (selN x o z) (upd regs r t) := by
      cases x with
      | false => rfl
      | true => rfl
    rw [hst, hreg, hres]
    show Sim D R (stepM (rmTM D R) c) (selN x o z) (upd regs r t)
    refine And.intro ?_ ?_
    · rw [q_step D R c (.qq pc) h0 hq rfl, hO]
    · intro r' hr'
      cases e' : Nat.beq r' r with
      | false =>
        rw [upd_other' regs r r' t e']
        refine keepOther _ hO (fun r'' _ e'' => ?_) (fun _ _ => rfl) r' hr' e'
        show selL (Nat.beq (r'' + 1) (r + 1)) [] _ = _
        rw [beq_succ, e'']
        rfl
      | true =>
        have er : r' = r := beq_eq r' r e'
        subst er
        rw [upd_same']
        refine And.intro ?_ ?_
        · intro j bit
          rw [tape_step D R c (.qq pc) h0 hq rfl (r' + 1) hr' j bit, hO, hht]
          show sel (Nat.beq j t.length) (nthd (selL (Nat.beq (r' + 1) (r' + 1)) [] _) bit) _ = _
          rw [beq_self' (r' + 1), ht r' hr' j bit, hreg, inp_rv_cons]
          cases ej : Nat.beq j t.length with
          | false => rfl
          | true =>
            rw [beq_eq j t.length ej]
            show false = inpBit (rv t) t.length bit
            rw [inp_high (rv t) t.length bit (Nat.le_of_eq (rv_len t))]
        · rw [head_step D R c (.qq pc) h0 hq rfl (r' + 1) hr', hO, hht]
          rfl

theorem sim_jmp (D : List Ins) (R : Nat) (c : MC) (pc l : Nat) (regs : Nat -> List Bool)
    (hpc : nthI D pc = some (.jmp l)) (h0 : code (.bq pc) < mOf D) (hs : Sim D R c pc regs) :
    Sim D R (stepM (rmTM D R) c) l regs := by
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (.bq pc) =
      Out.mk (.bq l) (keepW (symsL (rmTM D R) c 0 (R + 1))) stayM := by
    show insB pc _ (nthI D pc) = _
    rw [hpc]
    rfl
  refine And.intro ?_ ?_
  · rw [q_step D R c (.bq pc) h0 hs.1 rfl, hO]
  · intro r' hr'
    have ⟨ht, hhd⟩ := hs.2 r' hr'
    refine And.intro ?_ ?_
    · intro j bit
      rw [tape_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hr' j bit, hO]
      show sel _ (nthd (symN (symsL (rmTM D R) c 0 (R + 1)) (r' + 1)) bit) _ = _
      rw [sym_reg D R c r' hr', keep_cells _ _ ht _ j bit, ht j bit]
    · rw [head_step D R c (.bq pc) h0 hs.1 rfl (r' + 1) hr', hO, hhd]
      rfl

end Found.Pnp394

#print axioms Found.Pnp394.keep_cells
#print axioms Found.Pnp394.sim_pop1
#print axioms Found.Pnp394.mvH_lt_succ
#print axioms Found.Pnp394.sim_pop2
#print axioms Found.Pnp394.sim_jmp
