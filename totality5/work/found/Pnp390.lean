/-
  T330 piece 390. found/Pnp390 -- the multi-tape Turing machine that runs a register program
  (direction RM -> TM of P_RM = P_TM).

  For a register program D using registers below R (R >= 17), rmTM D R has the tapes 0..R: tape 0
  the input, tape r + 1 register r (a stack laid as in Pnp388). Cells have 2 bits (nonblank, bit).
  The phase is a one-hot state (Pnp388). One step from phase p reading the symbols ss:
    * a1: run right over the input; at the first blank turn left (phase a2);
    * a2: move the input cell under the head onto register 13 (erase it, push its bit) and go left;
      at a blank go to bq 0;
    * bq pc: push r b writes (true, b) on tape r + 1 and moves right; pop r e z o moves tape r + 1
      left (phase qq pc); jmp l goes to bq l; past the end, move tape 17 left (phase h1);
    * qq pc: read the cell: blank -> bq e; (true, b) -> erase it, bq o if b else bq z;
    * h1: halt with the answer (nonblank && bit) of tape 17 (the top of register 16).
  Every tape that is not written writes back what it reads, every head that is not moved stays.
    * Out, symN, nbS, btS, keepW, stayM, upW, upM, insB, insQ, stepP, rmTM;
    * symN_symsL, step_rm: one step of rmTM from a non-halting phase p is the step given by
      stepP D p on the symbols under the heads.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp388
import found.Pnp20

namespace Found.Pnp390

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins nthI)
open Found.Pnp386 (Mv MTM MC fixL symAt symsL sel selN selC stepM)
open Found.Pnp388 (oh dc Ph code ph fixL_oh dc_oh ph_code)

/-- What one step does: the next phase, the cells written, the head moves. -/
structure Out where
  p : Ph
  w : Nat -> List Bool
  mv : Nat -> Mv

def symN : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | s :: _, 0 => s
  | _ :: l, i + 1 => symN l i

def nbS (ss : List (List Bool)) (i : Nat) : Bool := nthd (symN ss i) 0
def btS (ss : List (List Bool)) (i : Nat) : Bool := nthd (symN ss i) 1

def keepW (ss : List (List Bool)) : Nat -> List Bool := fun i => symN ss i
def stayM : Nat -> Mv := fun _ => .st

def selL : Bool -> List Bool -> List Bool -> List Bool
  | true, a, _ => a
  | false, _, b => b

def selM : Bool -> Mv -> Mv -> Mv
  | true, a, _ => a
  | false, _, b => b

def selO : Bool -> Out -> Out -> Out
  | true, a, _ => a
  | false, _, b => b

def upW (f : Nat -> List Bool) (k : Nat) (v : List Bool) : Nat -> List Bool :=
  fun i => selL (Nat.beq i k) v (f i)

def upM (f : Nat -> Mv) (k : Nat) (v : Mv) : Nat -> Mv :=
  fun i => selM (Nat.beq i k) v (f i)

/-- Phase bq pc: the instruction at pc. -/
def insB (pc : Nat) (ss : List (List Bool)) : Option Ins -> Out
  | none => Out.mk .h1 (keepW ss) (upM stayM 17 .lt)
  | some (.push r b) => Out.mk (.bq (pc + 1)) (upW (keepW ss) (r + 1) [true, b]) (upM stayM (r + 1) .rt)
  | some (.pop r _ _ _) => Out.mk (.qq pc) (keepW ss) (upM stayM (r + 1) .lt)
  | some (.jmp l) => Out.mk (.bq l) (keepW ss) stayM

/-- Phase qq pc: the second step of a pop. -/
def insQ (pc : Nat) (ss : List (List Bool)) : Option Ins -> Out
  | none => Out.mk (.qq pc) (keepW ss) stayM
  | some (.push _ _) => Out.mk (.qq pc) (keepW ss) stayM
  | some (.pop r e z o) =>
      selO (nbS ss (r + 1))
        (Out.mk (.bq (selN (btS ss (r + 1)) o z)) (upW (keepW ss) (r + 1) []) stayM)
        (Out.mk (.bq e) (keepW ss) stayM)
  | some (.jmp _) => Out.mk (.qq pc) (keepW ss) stayM

def stepP (D : List Ins) (ss : List (List Bool)) : Ph -> Out
  | .a1 => selO (nbS ss 0) (Out.mk .a1 (keepW ss) (upM stayM 0 .rt)) (Out.mk .a2 (keepW ss) (upM stayM 0 .lt))
  | .a2 => selO (nbS ss 0)
      (Out.mk .a2 (upW (upW (keepW ss) 0 []) 14 [true, btS ss 0]) (upM (upM stayM 0 .lt) 14 .rt))
      (Out.mk (.bq 0) (keepW ss) stayM)
  | .h1 => Out.mk (.hn (nbS ss 17 && btS ss 17)) (keepW ss) stayM
  | .hn b => Out.mk (.hn b) (keepW ss) stayM
  | .bq pc => insB pc ss (nthI D pc)
  | .qq pc => insQ pc ss (nthI D pc)

def isHn : Ph -> Bool
  | .hn _ => true
  | .a1 => false
  | .a2 => false
  | .h1 => false
  | .bq _ => false
  | .qq _ => false

def ansOf : Ph -> Bool
  | .hn b => b
  | .a1 => false
  | .a2 => false
  | .h1 => false
  | .bq _ => false
  | .qq _ => false

/-- The number of state bits: codes up to bq |D| and qq (|D| - 1). -/
def mOf (D : List Ins) : Nat := Found.Pnp388.dbl D.length + 7

def rmTM (D : List Ins) (R : Nat) : MTM :=
  MTM.mk R 0 (mOf D) (oh (mOf D) 0)
    (fun q ss => oh (mOf D) (code (stepP D ss (ph (dc q))).p))
    (fun q ss => (stepP D ss (ph (dc q))).w)
    (fun q ss => (stepP D ss (ph (dc q))).mv)
    (fun q => isHn (ph (dc q)))
    (fun q => ansOf (ph (dc q)))

theorem symN_symsL (M : MTM) (c : MC) : forall (n k i : Nat), i < n -> symN (symsL M c k n) i = symAt M c (k + i)
  | 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _, 0, _ => rfl
  | n + 1, k, i + 1, h => by
    show symN (symsL M c (k + 1) n) i = symAt M c (k + (i + 1))
    rw [symN_symsL M c n (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

/-- One step of rmTM from the state of a non-halting phase p. -/
theorem step_rm (D : List Ins) (R : Nat) (c : MC) (p : Ph) (hp : code p < mOf D) (hq : c.q = oh (mOf D) (code p))
    (hh : isHn p = false) :
    stepM (rmTM D R) c =
      MC.mk
        (fun i j b => sel (Nat.ble i R && Nat.beq j (c.heads i))
          (nthd ((stepP D (symsL (rmTM D R) c 0 (R + 1)) p).w i) b) (c.tapes i j b))
        (fun i => selN (Nat.ble i R) (Found.Pnp386.mvH ((stepP D (symsL (rmTM D R) c 0 (R + 1)) p).mv i) (c.heads i)) (c.heads i))
        (oh (mOf D) (code (stepP D (symsL (rmTM D R) c 0 (R + 1)) p).p)) := by
  have hd : ph (dc c.q) = p := by rw [hq, dc_oh _ _ hp, ph_code]
  show selC (isHn (ph (dc c.q))) c
    (MC.mk
      (fun i j b => sel (Nat.ble i R && Nat.beq j (c.heads i))
        (nthd ((stepP D (symsL (rmTM D R) c 0 (R + 1)) (ph (dc c.q))).w i) b) (c.tapes i j b))
      (fun i => selN (Nat.ble i R)
        (Found.Pnp386.mvH ((stepP D (symsL (rmTM D R) c 0 (R + 1)) (ph (dc c.q))).mv i) (c.heads i)) (c.heads i))
      (fixL (mOf D) (oh (mOf D) (code (stepP D (symsL (rmTM D R) c 0 (R + 1)) (ph (dc c.q))).p)))) = _
  rw [hd, hh, fixL_oh]
  rfl

end Found.Pnp390

#print axioms Found.Pnp390.symN_symsL
#print axioms Found.Pnp390.step_rm
