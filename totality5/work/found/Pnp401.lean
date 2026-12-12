/-
  T330 piece 401. found/Pnp401 -- the multi-tape Turing machine as a stack machine (direction
  TM -> RM of P_RM = P_TM).

  A stack configuration SC holds the state and, for every tape i, the two stacks of cells of
  Pnp400. stepS reads the top cells of the right stacks, and (unless the state halts) goes to the
  next state and applies mvS on every tape i <= nt with the written cell cut to w + 2 bits.
  SRep M c sc says that c and sc have the same state and that every tape i <= nt of c is held by
  the stacks of sc. Proved: one Turing step keeps SRep (sstep), and so do t steps (srun).
    * SC, symS, symsS, selSC, selLL, stepT, stepS, runS, SRep, stepMC;
    * nthd_fixL, trep_congr, syms_eq, step_mc, mc_tape, mc_head, sstep, srun.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp400
import found.Pnp118

namespace Found.Pnp401

open Found.Pnp1 (read)
open Found.Pnp7 (nthd)
open Found.Pnp386 (Mv MTM MC symAt symsL sel selN selC stepM runM mvH fixL step_halt)
open Found.Pnp400 (topC TRep mvS rd_top tstep)
open Found.Pnp118 (le_ble)

structure SC where
  q : List Bool
  Ls : Nat -> List (List Bool)
  Rs : Nat -> List (List Bool)

variable (M : MTM)

/-- The symbol on top of the right stack of tape i. -/
def symS (sc : SC) (i : Nat) : List Bool := read (fun b => nthd (topC (sc.Rs i)) b) 0 (M.w + 2)

def symsS (sc : SC) : Nat -> Nat -> List (List Bool)
  | _, 0 => []
  | k, n + 1 => symS M sc k :: symsS sc (k + 1) n

def selSC : Bool -> SC -> SC -> SC
  | true, a, _ => a
  | false, _, b => b

def selLL : Bool -> List (List Bool) -> List (List Bool) -> List (List Bool)
  | true, a, _ => a
  | false, _, b => b

/-- The stacks of tape i after a step from state q reading ss. -/
def stepT (sc : SC) (ss : List (List Bool)) (i : Nat) : List (List Bool) × List (List Bool) :=
  mvS (fixL (M.w + 2) (M.write sc.q ss i)) (M.move sc.q ss i) (sc.Ls i) (sc.Rs i)

def stepS (sc : SC) : SC :=
  selSC (M.halt sc.q) sc
    (SC.mk (fixL M.m (M.next sc.q (symsS M sc 0 (M.nt + 1))))
      (fun i => selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).1 (sc.Ls i))
      (fun i => selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).2 (sc.Rs i)))

def runS : Nat -> SC -> SC
  | 0, sc => sc
  | t + 1, sc => stepS M (runS t sc)

def SRep (c : MC) (sc : SC) : Prop :=
  c.q = sc.q /\ forall i, i <= M.nt -> TRep (M.w + 2) (c.tapes i) (c.heads i) (sc.Ls i) (sc.Rs i)

/-- The configuration after a non-halting step from state q reading ss. -/
def stepMC (c : MC) (q : List Bool) (ss : List (List Bool)) : MC :=
  MC.mk (fun i j b => sel (Nat.ble i M.nt && Nat.beq j (c.heads i)) (nthd (M.write q ss i) b) (c.tapes i j b))
    (fun i => selN (Nat.ble i M.nt) (mvH (M.move q ss i) (c.heads i)) (c.heads i))
    (fixL M.m (M.next q ss))

theorem nthd_fixL : forall (n : Nat) (l : List Bool) (b : Nat), b < n -> nthd (fixL n l) b = nthd l b
  | 0, _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, [], 0, _ => rfl
  | n + 1, [], b + 1, h => nthd_fixL n [] b (Nat.lt_of_succ_lt_succ h)
  | _ + 1, _ :: _, 0, _ => rfl
  | n + 1, _ :: l, b + 1, h => nthd_fixL n l b (Nat.lt_of_succ_lt_succ h)

theorem trep_congr (n : Nat) (t t' : Nat -> Nat -> Bool) (h h' : Nat) (L R : List (List Bool))
    (hr : TRep n t h L R) (ht : forall j b, t' j b = t j b) (hh : h' = h) : TRep n t' h' L R :=
  And.intro (hh.trans hr.1) (fun j b hb => (ht j b).trans (hr.2 j b hb))

theorem syms_eq (c : MC) (sc : SC) (hs : SRep M c sc) :
    forall n k, k + n <= M.nt + 1 -> symsL M c k n = symsS M sc k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
    have hk : k <= M.nt := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right k n)) h)
    have e1 : symAt M c k = symS M sc k := rd_top (M.w + 2) (c.tapes k) (c.heads k) _ _ (hs.2 k hk)
    have h' : k + 1 + n <= M.nt + 1 := by
      rw [Nat.add_right_comm k 1 n]
      exact h
    show symAt M c k :: symsL M c (k + 1) n = symS M sc k :: symsS M sc (k + 1) n
    rw [e1, syms_eq c sc hs n (k + 1) h']

theorem step_mc (c : MC) (h : M.halt c.q = false) : stepM M c = stepMC M c c.q (symsL M c 0 (M.nt + 1)) := by
  unfold stepM
  rw [h]
  rfl

theorem mc_tape (c : MC) (q : List Bool) (ss : List (List Bool)) (i : Nat) (hi : i <= M.nt) (j b : Nat) :
    (stepMC M c q ss).tapes i j b = sel (Nat.beq j (c.heads i)) (nthd (M.write q ss i) b) (c.tapes i j b) := by
  show sel (Nat.ble i M.nt && Nat.beq j (c.heads i)) _ _ = _
  rw [le_ble i M.nt hi]
  rfl

theorem mc_head (c : MC) (q : List Bool) (ss : List (List Bool)) (i : Nat) (hi : i <= M.nt) :
    (stepMC M c q ss).heads i = mvH (M.move q ss i) (c.heads i) := by
  show selN (Nat.ble i M.nt) _ _ = _
  rw [le_ble i M.nt hi]
  rfl

/-- One Turing step keeps the stack representation. -/
theorem sstep (c : MC) (sc : SC) (hs : SRep M c sc) : SRep M (stepM M c) (stepS M sc) := by
  have hss := syms_eq M c sc hs (M.nt + 1) 0 (by rw [Nat.zero_add]; exact Nat.le_refl _)
  cases hh : M.halt sc.q with
  | true =>
    have hc : M.halt c.q = true := by rw [hs.1]; exact hh
    rw [step_halt M c hc]
    show SRep M c (selSC (M.halt sc.q) sc _)
    rw [hh]
    exact hs
  | false =>
    have hc : M.halt c.q = false := by rw [hs.1]; exact hh
    rw [step_mc M c hc, hss, hs.1]
    show SRep M (stepMC M c sc.q (symsS M sc 0 (M.nt + 1))) (selSC (M.halt sc.q) sc _)
    rw [hh]
    refine And.intro rfl ?_
    intro i hi
    have hb : Nat.ble i M.nt = true := le_ble i M.nt hi
    have hT := tstep (M.w + 2) (c.tapes i) (c.heads i) (sc.Ls i) (sc.Rs i)
      (fixL (M.w + 2) (M.write sc.q (symsS M sc 0 (M.nt + 1)) i))
      (M.write sc.q (symsS M sc 0 (M.nt + 1)) i) (M.move sc.q (symsS M sc 0 (M.nt + 1)) i)
      (hs.2 i hi) (fun b hb' => nthd_fixL (M.w + 2) _ b hb')
    show TRep (M.w + 2) (fun j b => (stepMC M c sc.q (symsS M sc 0 (M.nt + 1))).tapes i j b)
      ((stepMC M c sc.q (symsS M sc 0 (M.nt + 1))).heads i)
      (selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).1 (sc.Ls i))
      (selLL (Nat.ble i M.nt) (stepT M sc (symsS M sc 0 (M.nt + 1)) i).2 (sc.Rs i))
    rw [hb]
    exact trep_congr (M.w + 2) _ _ _ _ _ _ hT
      (fun j b => mc_tape M c sc.q _ i hi j b) (mc_head M c sc.q _ i hi)

/-- t Turing steps keep the stack representation. -/
theorem srun (c : MC) (sc : SC) (hs : SRep M c sc) : forall t, SRep M (runM M t c) (runS M t sc)
  | 0 => hs
  | t + 1 => sstep M (runM M t c) (runS M t sc) (srun c sc hs t)

end Found.Pnp401

#print axioms Found.Pnp401.nthd_fixL
#print axioms Found.Pnp401.trep_congr
#print axioms Found.Pnp401.syms_eq
#print axioms Found.Pnp401.step_mc
#print axioms Found.Pnp401.mc_tape
#print axioms Found.Pnp401.mc_head
#print axioms Found.Pnp401.sstep
#print axioms Found.Pnp401.srun
