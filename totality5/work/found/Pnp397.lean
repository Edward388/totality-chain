/-
  T330 piece 397. found/Pnp397 -- the end stage of rmTM (direction RM -> TM of P_RM = P_TM).

  When the register program has run past its end (pc with no instruction), rmTM takes two more
  steps: phase bq pc moves the head of tape 17 (register 16) one cell left (phase h1), and phase h1
  reads that cell and halts in phase hn b with b = outBit (regs 16), the output bit of the register
  machine (Owf4). The halting flag and the answer of rmTM are read off the phase.
    * lt7, c_h1, c_hn, c_end, End1, end1, end2, halt_ph, acc_ph, end_sim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp396
import found.Owf4

namespace Found.Pnp397

open Found.Pnp20 (Ins nthI)
open Found.Pnp52 (rv)
open Found.Pnp386 (Mv MC symsL stepM mvH inpBit)
open Found.Pnp388 (oh Ph code dbl dc_oh ph_code inp_rv_top)
open Found.Pnp390 (Out keepW stayM upM stepP mOf rmTM isHn ansOf)
open Found.Pnp392 (Sim head_step q_step)
open Found.Pnp396 (sym_i m7 keep_tape)
open Found.Owf4 (outBit)

theorem lt7 (D : List Ins) (k : Nat) (h : k < 7) : k < mOf D := Nat.lt_of_lt_of_le h (m7 D)

theorem c_h1 (D : List Ins) : code Ph.h1 < mOf D := lt7 D 2 (Nat.le_add_left 3 4)

theorem c_hn (D : List Ins) : forall b : Bool, code (Ph.hn b) < mOf D
  | false => lt7 D 3 (Nat.le_add_left 4 3)
  | true => lt7 D 4 (Nat.le_add_left 5 2)

/-- The phase bq |D| has a state code. -/
theorem c_end (D : List Ins) : code (Ph.bq D.length) < mOf D :=
  Nat.add_lt_add_left (Nat.le_succ 6) (Found.Pnp388.dbl D.length)

/-- Phase h1 with register 16 (tape 17) holding l, its head one cell left of the end. -/
def End1 (D : List Ins) (c : MC) (l : List Bool) : Prop :=
  c.q = oh (mOf D) (code Ph.h1) /\ (forall j b, c.tapes 17 j b = inpBit (rv l) j b) /\
    c.heads 17 = mvH Mv.lt l.length

/-- Past the end: one step to phase h1, head of tape 17 one cell left. -/
theorem end1 (D : List Ins) (R : Nat) (hR : 17 <= R) (c : MC) (pc : Nat) (regs : Nat -> List Bool)
    (hpc : nthI D pc = none) (h0 : code (Ph.bq pc) < mOf D) (hs : Sim D R c pc regs) :
    End1 D (stepM (rmTM D R) c) (regs 16) := by
  have hO : stepP D (symsL (rmTM D R) c 0 (R + 1)) (Ph.bq pc) =
      Out.mk Ph.h1 (keepW (symsL (rmTM D R) c 0 (R + 1))) (upM stayM 17 Mv.lt) := by
    show Found.Pnp390.insB pc _ (nthI D pc) = _
    rw [hpc]
    rfl
  have ⟨ht, hh⟩ := hs.2 16 hR
  refine ⟨?_, ?_, ?_⟩
  · rw [q_step D R c (Ph.bq pc) h0 hs.1 rfl, hO]
  · exact keep_tape D R c (Ph.bq pc) h0 hs.1 rfl 17 hR _ ht (by rw [hO]; rfl)
  · rw [head_step D R c (Ph.bq pc) h0 hs.1 rfl 17 hR, hO, hh]
    rfl

/-- Phase h1: read the top of register 16 and halt with its bit. -/
theorem end2 (D : List Ins) (R : Nat) (hR : 17 <= R) (c : MC) (l : List Bool) (hs : End1 D c l) :
    (stepM (rmTM D R) c).q = oh (mOf D) (code (Ph.hn (outBit l))) := by
  have ⟨hq, ht, hh⟩ := hs
  rw [q_step D R c Ph.h1 (c_h1 D) hq rfl]
  show oh (mOf D) (code (Ph.hn (Found.Pnp7.nthd (Found.Pnp390.symN (symsL (rmTM D R) c 0 (R + 1)) 17) 0 &&
    Found.Pnp7.nthd (Found.Pnp390.symN (symsL (rmTM D R) c 0 (R + 1)) 17) 1))) = _
  rw [sym_i D R c 17 hR, hh]
  show oh (mOf D) (code (Ph.hn (c.tapes 17 (mvH Mv.lt l.length) 0 && c.tapes 17 (mvH Mv.lt l.length) 1))) = _
  rw [ht, ht]
  cases l with
  | nil => rfl
  | cons b l =>
    show oh (mOf D) (code (Ph.hn (inpBit (rv (b :: l)) l.length 0 && inpBit (rv (b :: l)) l.length 1))) = _
    rw [inp_rv_top, inp_rv_top]
    rfl

/-- The halting flag of rmTM on the state of phase p. -/
theorem halt_ph (D : List Ins) (R : Nat) (p : Ph) (hp : code p < mOf D) :
    (rmTM D R).halt (oh (mOf D) (code p)) = isHn p := by
  show isHn (Found.Pnp388.ph (Found.Pnp388.dc (oh (mOf D) (code p)))) = _
  rw [dc_oh _ _ hp, ph_code]

/-- The answer of rmTM on the state of phase p. -/
theorem acc_ph (D : List Ins) (R : Nat) (p : Ph) (hp : code p < mOf D) :
    (rmTM D R).acc (oh (mOf D) (code p)) = ansOf p := by
  show ansOf (Found.Pnp388.ph (Found.Pnp388.dc (oh (mOf D) (code p)))) = _
  rw [dc_oh _ _ hp, ph_code]

/-- Two steps past the end: rmTM halts with the output bit of register 16. -/
theorem end_sim (D : List Ins) (R : Nat) (hR : 17 <= R) (c : MC) (pc : Nat) (regs : Nat -> List Bool)
    (hpc : nthI D pc = none) (h0 : code (Ph.bq pc) < mOf D) (hs : Sim D R c pc regs) :
    (rmTM D R).halt (stepM (rmTM D R) (stepM (rmTM D R) c)).q = true /\
      (rmTM D R).acc (stepM (rmTM D R) (stepM (rmTM D R) c)).q = outBit (regs 16) := by
  have e := end2 D R hR _ (regs 16) (end1 D R hR c pc regs hpc h0 hs)
  rw [e]
  exact And.intro (halt_ph D R _ (c_hn D _)) (acc_ph D R _ (c_hn D _))

end Found.Pnp397

#print axioms Found.Pnp397.lt7
#print axioms Found.Pnp397.c_h1
#print axioms Found.Pnp397.c_hn
#print axioms Found.Pnp397.c_end
#print axioms Found.Pnp397.end1
#print axioms Found.Pnp397.end2
#print axioms Found.Pnp397.halt_ph
#print axioms Found.Pnp397.acc_ph
#print axioms Found.Pnp397.end_sim
