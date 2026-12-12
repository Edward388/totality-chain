/-
  T330 piece 386. found/Pnp386 -- the standard multi-tape Turing machine and the classes P_TM and
  NP_TM on bit strings (the machine side of O0 <-> standard P != NP).

  A machine has nt + 1 one-way infinite tapes (tape 0 holds the input), cells of w + 2 bits (all
  false is the blank, so the alphabet has 2^(w+2) symbols and includes 0, 1 and the blank), and
  states of m bits. From state q reading the symbols ss of the tapes 0..nt it goes to next q ss,
  writes write q ss i on tape i and moves head i by move q ss i (left, right or stay; left at cell 0
  stays). Halting states (halt q) do not move. The input x is laid on tape 0 as cells
  (true, x_j) at cells 0..|x|-1, all heads at cell 0. M decides L within the polynomial e when on
  every x it halts after some N <= e(|x|) steps with acc q = L x. NP_TM uses certificates through
  Pnp4.enc, exactly as Owf4.InNPrm. Every step is one Turing step, so time is the standard one.
    * Mv, MTM, MC, fixL, mvH, symAt, symsL, sel, selC, stepM, runM, inpBit, initM;
    * DecTM, InPtm, InNPtm;
    * fixL_len, symsL_len, step_halt, run_add, run_halt, mvH_le, initM_head, initM_bit, heads_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp3
import found.Pnp4
import found.Pnp7

namespace Found.Pnp386

open Found.Pnp1 (read)
open Found.Pnp3 (PE pe)
open Found.Pnp7 (nthd length_read)

/-- Head moves. -/
inductive Mv where
  | lt : Mv
  | rt : Mv
  | st : Mv

/-- A multi-tape Turing machine: tapes 0..nt, cells of w + 2 bits, states of m bits. -/
structure MTM where
  nt : Nat
  w : Nat
  m : Nat
  q0 : List Bool
  next : List Bool -> List (List Bool) -> List Bool
  write : List Bool -> List (List Bool) -> Nat -> List Bool
  move : List Bool -> List (List Bool) -> Nat -> Mv
  halt : List Bool -> Bool
  acc : List Bool -> Bool

/-- Configurations: tape i, cell j, bit b; head positions; state. -/
structure MC where
  tapes : Nat -> Nat -> Nat -> Bool
  heads : Nat -> Nat
  q : List Bool

/-- The first n bits of a list, padded with false. -/
def fixL : Nat -> List Bool -> List Bool
  | 0, _ => []
  | n + 1, [] => false :: fixL n []
  | n + 1, b :: l => b :: fixL n l

def mvH : Mv -> Nat -> Nat
  | .lt, 0 => 0
  | .lt, h + 1 => h
  | .rt, h => h + 1
  | .st, h => h

def sel : Bool -> Bool -> Bool -> Bool
  | true, a, _ => a
  | false, _, b => b

def selN : Bool -> Nat -> Nat -> Nat
  | true, a, _ => a
  | false, _, b => b

def selC : Bool -> MC -> MC -> MC
  | true, c, _ => c
  | false, _, d => d

variable (M : MTM)

/-- The symbol under head i. -/
def symAt (c : MC) (i : Nat) : List Bool := read (c.tapes i (c.heads i)) 0 (M.w + 2)

/-- The symbols under the heads k..k+n-1. -/
def symsL (c : MC) : Nat -> Nat -> List (List Bool)
  | _, 0 => []
  | k, n + 1 => symAt M c k :: symsL c (k + 1) n

/-- One step (halting states stay). -/
def stepM (c : MC) : MC :=
  selC (M.halt c.q) c
    (MC.mk
      (fun i j b => sel (Nat.ble i M.nt && Nat.beq j (c.heads i))
        (nthd (M.write c.q (symsL M c 0 (M.nt + 1)) i) b) (c.tapes i j b))
      (fun i => selN (Nat.ble i M.nt) (mvH (M.move c.q (symsL M c 0 (M.nt + 1)) i) (c.heads i)) (c.heads i))
      (fixL M.m (M.next c.q (symsL M c 0 (M.nt + 1)))))

def runM : Nat -> MC -> MC
  | 0, c => c
  | t + 1, c => stepM M (runM t c)

/-- The input laid on cells: cell j < |x| holds (true, x_j). -/
def inpBit : List Bool -> Nat -> Nat -> Bool
  | [], _, _ => false
  | _ :: _, 0, 0 => true
  | a :: _, 0, 1 => a
  | _ :: _, 0, _ + 2 => false
  | _ :: x, j + 1, b => inpBit x j b

def initM (x : List Bool) : MC :=
  MC.mk (fun i j b => sel (Nat.beq i 0) (inpBit x j b) false) (fun _ => 0) (fixL M.m M.q0)

/-- M decides L within the polynomial e. -/
def DecTM (e : PE) (L : List Bool -> Bool) : Prop :=
  forall x, Exists fun N => N <= pe e x.length /\ M.halt (runM M N (initM M x)).q = true /\
    M.acc (runM M N (initM M x)).q = L x

end Found.Pnp386

namespace Found.Pnp386

open Found.Pnp3 (PE pe)

def InPtm (L : List Bool -> Bool) : Prop := Exists fun M : MTM => Exists fun e : PE => DecTM M e L

def InNPtm (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun b : PE => InPtm V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ V (Found.Pnp4.enc x w) = true

theorem fixL_len : forall (n : Nat) (l : List Bool), (fixL n l).length = n
  | 0, _ => rfl
  | n + 1, [] => congrArg Nat.succ (fixL_len n [])
  | n + 1, _ :: l => congrArg Nat.succ (fixL_len n l)

theorem symsL_len (M : MTM) (c : MC) : forall (n k : Nat), (symsL M c k n).length = n
  | 0, _ => rfl
  | n + 1, k => congrArg Nat.succ (symsL_len M c n (k + 1))

theorem step_halt (M : MTM) (c : MC) (h : M.halt c.q = true) : stepM M c = c := by
  unfold stepM
  rw [h]
  try rfl

theorem run_add (M : MTM) (c : MC) (N : Nat) : forall t, runM M (N + t) c = runM M t (runM M N c)
  | 0 => rfl
  | t + 1 => congrArg (stepM M) (run_add M c N t)

theorem run_halt (M : MTM) (c : MC) (N : Nat) (h : M.halt (runM M N c).q = true) :
    forall t, runM M (N + t) c = runM M N c
  | 0 => rfl
  | t + 1 => by
    show stepM M (runM M (N + t) c) = runM M N c
    rw [run_halt M c N h t]
    exact step_halt M _ h

theorem mvH_le (v : Mv) (h : Nat) : mvH v h <= h + 1 := by
  cases v with
  | lt =>
    cases h with
    | zero => exact Nat.zero_le 1
    | succ h => exact Nat.le_succ_of_le (Nat.le_succ h)
  | rt => exact Nat.le_refl _
  | st => exact Nat.le_succ h

theorem initM_head (M : MTM) (x : List Bool) (i : Nat) : (initM M x).heads i = 0 := rfl

theorem initM_bit (M : MTM) (x : List Bool) (j b : Nat) : (initM M x).tapes 0 j b = inpBit x j b := rfl

/-- After t steps every head is at most at cell t. -/
theorem heads_le (M : MTM) (x : List Bool) : forall (t i : Nat), (runM M t (initM M x)).heads i <= t
  | 0, _ => Nat.le_refl 0
  | t + 1, i => by
    show (stepM M (runM M t (initM M x))).heads i <= t + 1
    unfold stepM
    cases M.halt (runM M t (initM M x)).q with
    | true => exact Nat.le_succ_of_le (heads_le M x t i)
    | false =>
      show selN (Nat.ble i M.nt) _ _ <= t + 1
      cases Nat.ble i M.nt with
      | true => exact Nat.le_trans (mvH_le _ _) (Nat.succ_le_succ (heads_le M x t i))
      | false => exact Nat.le_succ_of_le (heads_le M x t i)

end Found.Pnp386

#print axioms Found.Pnp386.fixL_len
#print axioms Found.Pnp386.symsL_len
#print axioms Found.Pnp386.step_halt
#print axioms Found.Pnp386.run_add
#print axioms Found.Pnp386.run_halt
#print axioms Found.Pnp386.mvH_le
#print axioms Found.Pnp386.initM_head
#print axioms Found.Pnp386.initM_bit
#print axioms Found.Pnp386.heads_le
