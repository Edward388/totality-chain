/-
  T330 piece 2302. found/Pnp2302 -- accepting by a checked record (cell 3, (S0'): the record version of a register
  machine decision).

  fin p r pc s t is the content of register r after replaying it along the record t. If every register passes its
  check, the real run of length |t| ends at the replayed counter with every register equal to its replayed content
  (trace_full). Registers not named by the program (r >= regB p, regB the sum of the named registers plus one) pass
  their checks automatically (stk_free), so the checks for r < regB p suffice (all_regs). RecOk p x t: the record
  passes the checks of the registers below regB p from the input configuration and replays to the halting counter
  |p|. Then the run halts after |t| steps with the replayed registers (rec_sound); the true record of a halting run
  is a RecOk record with the real final registers (rec_complete); a halted run never moves (run_halt), so two halting
  runs from the same start end with the same registers (halt_regs) and the output bit read from a RecOk record is the
  decision of the program (rec_out).
    * insR, regB, fin, nth_regB, beq_ne, stk_free, all_regs, trace_full, nth_len, run_halt, halt_regs,
      RecOk, recOut, rec_sound, rec_complete, rec_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2301
import found.Pnp21
import found.Pnp59

namespace Found.Pnp2302

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg selR upd nthI popTo exec step run run_add)
open Found.Pnp21 (Runs)
open Found.Pnp59 (inpR)
open Found.Owf4 (outBit)
open Found.Pnp2300 (obs tl beqO beq_eq nextPc replay stkStep stk one_step)
open Found.Pnp2301 (popObs trueTr true_ok len_trueTr true_replay)

/-- One more than the register an instruction names (0 for a jump). -/
def insR : Ins -> Nat
  | .push r _ => r + 1
  | .pop r _ _ _ => r + 1
  | .jmp _ => 0

def regB : List Ins -> Nat
  | [] => 0
  | i :: p => insR i + regB p

/-- The content of register r after the record. -/
def fin (p : List Ins) (r : Nat) : Nat -> List Bool -> List (Option Bool) -> List Bool
  | _, s, [] => s
  | pc, s, o :: t => match stkStep r (nthI p pc) s o with
    | none => s
    | some s' => fin p r (nextPc (nthI p pc) pc o) s' t

theorem nth_regB : forall (p : List Ins) (pc : Nat) (i : Ins), nthI p pc = some i -> insR i <= regB p
  | [], _, _, h => by cases h
  | j :: p, 0, i, h => by
    have e : j = i := Option.some.inj h
    rw [<- e]
    exact Nat.le_add_right _ _
  | j :: p, pc + 1, i, h => Nat.le_trans (nth_regB p pc i h) (Nat.le_add_left _ _)

theorem beq_ne (r r0 : Nat) (h : r0 + 1 <= r) : Nat.beq r r0 = false := by
  cases hb : Nat.beq r r0 with
  | false => rfl
  | true =>
    have e := beq_eq r r0 hb
    rw [e] at h
    exact absurd h (Nat.not_succ_le_self r0)

theorem stk_free (p : List Ins) (r : Nat) (hr : regB p <= r) :
    forall (t : List (Option Bool)) (pc : Nat) (s : List Bool), stk p r pc s t = true /\ fin p r pc s t = s
  | [], _, _ => And.intro rfl rfl
  | o :: t, pc, s => by
    have hs : stkStep r (nthI p pc) s o = some s := by
      cases hi : nthI p pc with
      | none => rfl
      | some i =>
        have hb := nth_regB p pc i hi
        cases i with
        | jmp _ => rfl
        | push r0 b =>
          show (match Nat.beq r r0 with | true => some (b :: s) | false => some s) = some s
          rw [beq_ne r r0 (Nat.le_trans hb hr)]
        | pop r0 e z oo =>
          show (match Nat.beq r r0 with
            | false => some s
            | true => match beqO (obs s) o with | true => some (tl s) | false => none) = some s
          rw [beq_ne r r0 (Nat.le_trans hb hr)]
    have ih := stk_free p r hr t (nextPc (nthI p pc) pc o) s
    show (match stkStep r (nthI p pc) s o with
        | none => false
        | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true /\
      (match stkStep r (nthI p pc) s o with
        | none => s
        | some s' => fin p r (nextPc (nthI p pc) pc o) s' t) = s
    rw [hs]
    exact ih

theorem all_regs (p : List Ins) (t : List (Option Bool)) (pc : Nat) (regs : Nat -> List Bool)
    (h : forall r, r < regB p -> stk p r pc (regs r) t = true) : forall r, stk p r pc (regs r) t = true := fun r =>
  match Nat.lt_or_ge r (regB p) with
  | Or.inl hl => h r hl
  | Or.inr hg => (stk_free p r hg t pc (regs r)).1

/-- If every register passes its check, the real run ends at the replayed counter and registers. -/
theorem trace_full (p : List Ins) : forall (t : List (Option Bool)) (pc : Nat) (regs : Nat -> List Bool),
    (forall r, stk p r pc (regs r) t = true) ->
    (run p t.length (Cfg.mk pc regs)).pc = replay p pc t /\
    forall r, (run p t.length (Cfg.mk pc regs)).regs r = fin p r pc (regs r) t
  | [], _, _, _ => And.intro rfl (fun _ => rfl)
  | o :: t, pc, regs, h => by
    have hn : forall r, Not (stkStep r (nthI p pc) (regs r) o = none) := fun r e => by
      have hr' : (match stkStep r (nthI p pc) (regs r) o with
        | none => false
        | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true := h r
      rw [e] at hr'
      exact Bool.noConfusion hr'
    have ⟨hpc, hreg⟩ := one_step p pc regs o hn
    have hrest : forall r, stk p r (exec (Cfg.mk pc regs) (nthI p pc)).pc
        ((exec (Cfg.mk pc regs) (nthI p pc)).regs r) t = true := fun r => by
      have hr' : (match stkStep r (nthI p pc) (regs r) o with
        | none => false
        | some s' => stk p r (nextPc (nthI p pc) pc o) s' t) = true := h r
      rw [hreg r] at hr'
      rw [hpc]
      exact hr'
    have hfin : forall r, fin p r pc (regs r) (o :: t) =
        fin p r (exec (Cfg.mk pc regs) (nthI p pc)).pc ((exec (Cfg.mk pc regs) (nthI p pc)).regs r) t := fun r => by
      show (match stkStep r (nthI p pc) (regs r) o with
        | none => regs r
        | some s' => fin p r (nextPc (nthI p pc) pc o) s' t) = _
      rw [hreg r, hpc]
    show (run p t.length (exec (Cfg.mk pc regs) (nthI p pc))).pc = replay p (nextPc (nthI p pc) pc o) t /\
      forall r, (run p t.length (exec (Cfg.mk pc regs) (nthI p pc))).regs r = fin p r pc (regs r) (o :: t)
    rw [<- hpc]
    have hf2 := hfin
    cases hc : exec (Cfg.mk pc regs) (nthI p pc) with
    | mk pc' regs' =>
      rw [hc] at hrest hf2
      have ih := trace_full p t pc' regs' hrest
      exact And.intro ih.1 (fun r => (ih.2 r).trans (hf2 r).symm)

theorem nth_len : forall p : List Ins, nthI p p.length = none
  | [] => rfl
  | _ :: p => nth_len p

theorem run_halt (p : List Ins) (regs : Nat -> List Bool) :
    forall k, run p k (Cfg.mk p.length regs) = Cfg.mk p.length regs
  | 0 => rfl
  | k + 1 => by
    show run p k (exec (Cfg.mk p.length regs) (nthI p p.length)) = _
    rw [nth_len p]
    exact run_halt p regs k

theorem halt_le (p : List Ins) (c : Cfg) (M d : Nat) (hM : (run p M c).pc = p.length) :
    forall r, (run p (M + d) c).regs r = (run p M c).regs r := by
  rw [run_add]
  cases hc : run p M c with
  | mk pc' regs' =>
    rw [hc] at hM
    have e : pc' = p.length := hM
    subst e
    intro r
    rw [run_halt p regs' d]

theorem halt_regs (p : List Ins) (c : Cfg) (M N : Nat) (hM : (run p M c).pc = p.length)
    (hN : (run p N c).pc = p.length) : forall r, (run p N c).regs r = (run p M c).regs r := fun r =>
  match Nat.lt_or_ge N M with
  | Or.inl hl => match Found.Pnp85.le_dest (Nat.le_of_lt hl) with
    | ⟨d, hd⟩ => by rw [<- hd]; exact (halt_le p c N d hN r).symm
  | Or.inr hg => match Found.Pnp85.le_dest hg with
    | ⟨d, hd⟩ => by rw [<- hd]; exact halt_le p c M d hM r

/-- A record that passes the checks from the input and replays to the halting counter. -/
def RecOk (p : List Ins) (x : List Bool) (t : List (Option Bool)) : Prop :=
  (forall r, r < regB p -> stk p r 0 (inpR x r) t = true) /\ replay p 0 t = p.length

def recOut (p : List Ins) (x : List Bool) (t : List (Option Bool)) : Bool := outBit (fin p 16 0 (inpR x 16) t)

theorem rec_sound (p : List Ins) (x : List Bool) (t : List (Option Bool)) (h : RecOk p x t) :
    Runs p t.length 0 (inpR x) p.length (fun r => fin p r 0 (inpR x r) t) := by
  have hf := trace_full p t 0 (inpR x) (all_regs p t 0 (inpR x) h.1)
  exact And.intro (hf.1.trans h.2) hf.2

theorem rec_complete (p : List Ins) (x : List Bool) (N : Nat) (y : Nat -> List Bool)
    (h : Runs p N 0 (inpR x) p.length y) :
    RecOk p x (trueTr p N (Cfg.mk 0 (inpR x))) /\ (trueTr p N (Cfg.mk 0 (inpR x))).length = N /\
    forall r, fin p r 0 (inpR x r) (trueTr p N (Cfg.mk 0 (inpR x))) = y r := by
  have hok := fun r => true_ok p r N 0 (inpR x)
  have hf := trace_full p _ 0 (inpR x) hok
  rw [len_trueTr] at hf
  refine And.intro (And.intro (fun r _ => hok r) ?_) (And.intro (len_trueTr p N _) (fun r => (hf.2 r).symm.trans (h.2 r)))
  rw [true_replay]
  exact h.1

/-- The output read from a checked record is the output of the halting run. -/
theorem rec_out (p : List Ins) (x : List Bool) (N : Nat) (y : Nat -> List Bool) (t : List (Option Bool))
    (h : Runs p N 0 (inpR x) p.length y) (ht : RecOk p x t) : recOut p x t = outBit (y 16) := by
  have hs := rec_sound p x t ht
  have e := halt_regs p (Cfg.mk 0 (inpR x)) t.length N hs.1 h.1 16
  show outBit (fin p 16 0 (inpR x 16) t) = outBit (y 16)
  have h1 : (run p t.length (Cfg.mk 0 (inpR x))).regs 16 = fin p 16 0 (inpR x 16) t := hs.2 16
  rw [<- h1, <- e, h.2 16]

end Found.Pnp2302
#print axioms Found.Pnp2302.insR
#print axioms Found.Pnp2302.regB
#print axioms Found.Pnp2302.fin
#print axioms Found.Pnp2302.nth_regB
#print axioms Found.Pnp2302.beq_ne
#print axioms Found.Pnp2302.stk_free
#print axioms Found.Pnp2302.all_regs
#print axioms Found.Pnp2302.trace_full
#print axioms Found.Pnp2302.nth_len
#print axioms Found.Pnp2302.run_halt
#print axioms Found.Pnp2302.halt_le
#print axioms Found.Pnp2302.halt_regs
#print axioms Found.Pnp2302.RecOk
#print axioms Found.Pnp2302.recOut
#print axioms Found.Pnp2302.rec_sound
#print axioms Found.Pnp2302.rec_complete
#print axioms Found.Pnp2302.rec_out
