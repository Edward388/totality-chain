/-
  T330 piece 388. found/Pnp388 -- tools for running a register machine on the multi-tape Turing
  machine of Pnp386: one-hot states, the phases of the simulation, and stacks laid on tapes.

  The simulating machine keeps its phase in a one-hot state of m bits (oh m k: true at k only; dc
  reads the first true). The phases are: a1, a2 (copy the input onto the tape of register 13), bq pc
  (run the instruction at pc), qq pc (second step of a pop), h1 (read the output bit) and hn b
  (halted, answer b); ph (code p) = p. A register holding l is laid on its tape as the cells of
  rv l (Pnp52; the top of the stack is the last nonblank cell) with the head just after it, so a
  push writes one cell at the head and a pop reads the cell left of it: inp_snoc, inp_high.
    * zs, oh, dc, Ph, dbl, phB, shP, ph, code, cellB;
    * zs_len, oh_len, dc_oh, fixL_id, fixL_oh, phB_b, phB_q, ph_code, inp_high, inp_bits,
      inp_cons0, inp_snoc, beq_self', inp_rv_cons, inp_rv_top.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp386
import found.Pnp52

namespace Found.Pnp388

open Found.Pnp386 (fixL inpBit sel)
open Found.Pnp52 (rv rv_len)

def zs : Nat -> List Bool
  | 0 => []
  | n + 1 => false :: zs n

/-- One-hot list of length m with true at k (all false when k >= m). -/
def oh : Nat -> Nat -> List Bool
  | 0, _ => []
  | m + 1, 0 => true :: zs m
  | m + 1, k + 1 => false :: oh m k

/-- Index of the first true. -/
def dc : List Bool -> Nat
  | [] => 0
  | true :: _ => 0
  | false :: l => dc l + 1

theorem zs_len : forall n, (zs n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zs_len n)

theorem oh_len : forall m k, (oh m k).length = m
  | 0, _ => rfl
  | m + 1, 0 => congrArg Nat.succ (zs_len m)
  | m + 1, k + 1 => congrArg Nat.succ (oh_len m k)

theorem dc_oh : forall m k, k < m -> dc (oh m k) = k
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, 0, _ => rfl
  | m + 1, k + 1, h => congrArg Nat.succ (dc_oh m k (Nat.lt_of_succ_lt_succ h))

theorem fixL_id : forall l : List Bool, fixL l.length l = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (fixL_id l)

theorem fixL_oh (m k : Nat) : fixL m (oh m k) = oh m k := by
  have h := fixL_id (oh m k)
  rw [oh_len] at h
  exact h

/-- Phases of the simulation. -/
inductive Ph where
  | a1 : Ph
  | a2 : Ph
  | h1 : Ph
  | hn : Bool -> Ph
  | bq : Nat -> Ph
  | qq : Nat -> Ph

def dbl : Nat -> Nat
  | 0 => 0
  | n + 1 => dbl n + 2

def shP : Ph -> Ph
  | .a1 => .a1
  | .a2 => .a2
  | .h1 => .h1
  | .hn b => .hn b
  | .bq p => .bq (p + 1)
  | .qq p => .qq (p + 1)

def phB : Nat -> Ph
  | 0 => .bq 0
  | 1 => .qq 0
  | k + 2 => shP (phB k)

def ph : Nat -> Ph
  | 0 => .a1
  | 1 => .a2
  | 2 => .h1
  | 3 => .hn false
  | 4 => .hn true
  | n + 5 => phB n

def code : Ph -> Nat
  | .a1 => 0
  | .a2 => 1
  | .h1 => 2
  | .hn false => 3
  | .hn true => 4
  | .bq pc => dbl pc + 5
  | .qq pc => dbl pc + 1 + 5

theorem phB_b : forall pc, phB (dbl pc) = .bq pc
  | 0 => rfl
  | pc + 1 => by
    show shP (phB (dbl pc)) = Ph.bq (pc + 1)
    rw [phB_b pc]
    rfl

theorem phB_q : forall pc, phB (dbl pc + 1) = .qq pc
  | 0 => rfl
  | pc + 1 => by
    show shP (phB (dbl pc + 1)) = Ph.qq (pc + 1)
    rw [phB_q pc]
    rfl

theorem ph_code : forall p : Ph, ph (code p) = p
  | .a1 => rfl
  | .a2 => rfl
  | .h1 => rfl
  | .hn false => rfl
  | .hn true => rfl
  | .bq pc => phB_b pc
  | .qq pc => phB_q pc

/-- The cell holding b: (true, b), then false. -/
def cellB (b : Bool) : Nat -> Bool
  | 0 => true
  | 1 => b
  | _ + 2 => false

theorem inp_high : forall (l : List Bool) (j bit : Nat), l.length <= j -> inpBit l j bit = false
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: l, j + 1, bit, h => inp_high l j bit (Nat.le_of_succ_le_succ h)

theorem inp_bits : forall (l : List Bool) (j bit : Nat), inpBit l j (bit + 2) = false
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, j + 1, bit => inp_bits l j bit

theorem inp_cons0 (a : Bool) (l : List Bool) (bit : Nat) : inpBit (a :: l) 0 bit = cellB a bit := by
  cases bit with
  | zero => rfl
  | succ b =>
    cases b with
    | zero => rfl
    | succ _ => rfl

/-- Appending one cell. -/
theorem inp_snoc (b : Bool) : forall (l : List Bool) (j bit : Nat),
    inpBit (l ++ [b]) j bit = sel (Nat.beq j l.length) (cellB b bit) (inpBit l j bit)
  | [], 0, bit => inp_cons0 b [] bit
  | [], j + 1, _ => rfl
  | a :: l, 0, bit => by
    show inpBit (a :: (l ++ [b])) 0 bit = inpBit (a :: l) 0 bit
    rw [inp_cons0, inp_cons0]
  | _ :: l, j + 1, bit => inp_snoc b l j bit

theorem beq_self' : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

/-- The layout of b :: l is the layout of l with b at cell |l|. -/
theorem inp_rv_cons (b : Bool) (l : List Bool) (j bit : Nat) :
    inpBit (rv (b :: l)) j bit = sel (Nat.beq j l.length) (cellB b bit) (inpBit (rv l) j bit) := by
  show inpBit (rv l ++ [b]) j bit = _
  rw [inp_snoc b (rv l) j bit, rv_len]

/-- The top cell of the layout of b :: l. -/
theorem inp_rv_top (b : Bool) (l : List Bool) (bit : Nat) :
    inpBit (rv (b :: l)) l.length bit = cellB b bit := by
  rw [inp_rv_cons]
  rw [beq_self' l.length]
  rfl

end Found.Pnp388

#print axioms Found.Pnp388.zs_len
#print axioms Found.Pnp388.oh_len
#print axioms Found.Pnp388.dc_oh
#print axioms Found.Pnp388.fixL_id
#print axioms Found.Pnp388.fixL_oh
#print axioms Found.Pnp388.phB_b
#print axioms Found.Pnp388.phB_q
#print axioms Found.Pnp388.ph_code
#print axioms Found.Pnp388.inp_high
#print axioms Found.Pnp388.inp_bits
#print axioms Found.Pnp388.inp_cons0
#print axioms Found.Pnp388.inp_snoc
#print axioms Found.Pnp388.beq_self'
#print axioms Found.Pnp388.inp_rv_cons
#print axioms Found.Pnp388.inp_rv_top
