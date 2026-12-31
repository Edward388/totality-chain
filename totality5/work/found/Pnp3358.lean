/-
  T330 piece 3358. found/Pnp3358 -- H67 route (i), near-linear decider, step (b2) of the scan plan: a scan whose body sees
  the bit it popped.
  The loop of Pnp22 jumps to the same body on both bits, so the body cannot read the table. Here the pop at o goes to a
  body at z for the bit 0 and to a body at w for the bit 1; both end at e, where a jump returns to o. A body run fb b x
  takes nb b x steps and keeps the counter register. From o with the counter holding l, the loop runs stepsB l x steps
  and exits with iterB l x: the body for each bit applied after each pop (loopB_run). If every body run takes at most
  B steps, the whole scan takes at most (B + 2) |l| + 1 steps (stepsB_le).
    * stepsB, iterB, loopB_run, stepsB_le.
  CIC dependence: none.
-/
import found.Pnp22
import lib.Semi
namespace Found.Pnp3358
set_option autoImplicit false
open Found.Pnp20
open Found.Pnp21

variable (c : Nat) (nb : Bool -> (Nat -> List Bool) -> Nat) (fb : Bool -> (Nat -> List Bool) -> (Nat -> List Bool))

/-- steps of the scan. -/
def stepsB : List Bool -> (Nat -> List Bool) -> Nat
  | [], _ => 1
  | b :: l, x => ((1 + nb b (upd x c l)) + 1) + stepsB l (fb b (upd x c l))

/-- registers after the scan. -/
def iterB : List Bool -> (Nat -> List Bool) -> (Nat -> List Bool)
  | [], x => x
  | b :: l, x => iterB l (fb b (upd x c l))

/-- **the scan with a bit-dependent body.** -/
theorem loopB_run (prog : List Ins) (o z w e ex : Nat)
    (hpop : nthI prog o = some (.pop c ex z w))
    (hjmp : nthI prog e = some (.jmp o))
    (hb0 : forall x, Runs prog (nb false x) z x e (fb false x))
    (hb1 : forall x, Runs prog (nb true x) w x e (fb true x))
    (hkeep : forall b x, fb b x c = x c) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l ->
      Runs prog (stepsB c nb fb l x) o x ex (iterB c fb l x) := by
  intro l
  induction l with
  | nil =>
    intro x hx
    show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = ex /\
      forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = x i
    rw [hpop]
    show (popTo (Cfg.mk o x) c ex z w (x c)).pc = ex /\
      forall i, (popTo (Cfg.mk o x) c ex z w (x c)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | cons b l ih =>
    intro x hx
    have h3 : Runs prog 1 e (fb b (upd x c l)) o (fb b (upd x c l)) := by
      show (run prog 0 (exec (Cfg.mk e (fb b (upd x c l))) (nthI prog e))).pc = o /\
        forall i, (run prog 0 (exec (Cfg.mk e (fb b (upd x c l))) (nthI prog e))).regs i = fb b (upd x c l) i
      rw [hjmp]
      exact And.intro rfl (fun _ => rfl)
    have hc : fb b (upd x c l) c = l := (hkeep _ _).trans (upd_same x c l)
    have h4 := ih (fb b (upd x c l)) hc
    cases b with
    | false =>
      have h1 : Runs prog 1 o x z (upd x c l) := by
        show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = z /\
          forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
        rw [hpop]
        show (popTo (Cfg.mk o x) c ex z w (x c)).pc = z /\
          forall i, (popTo (Cfg.mk o x) c ex z w (x c)).regs i = upd x c l i
        rw [hx]
        exact And.intro rfl (fun _ => rfl)
      exact runs_seq prog _ _ o o ex x _ _
        (runs_seq prog _ _ o e o x _ _ (runs_seq prog _ _ o z e x _ _ h1 (hb0 (upd x c l))) h3) h4
    | true =>
      have h1 : Runs prog 1 o x w (upd x c l) := by
        show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = w /\
          forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
        rw [hpop]
        show (popTo (Cfg.mk o x) c ex z w (x c)).pc = w /\
          forall i, (popTo (Cfg.mk o x) c ex z w (x c)).regs i = upd x c l i
        rw [hx]
        exact And.intro rfl (fun _ => rfl)
      exact runs_seq prog _ _ o o ex x _ _
        (runs_seq prog _ _ o e o x _ _ (runs_seq prog _ _ o w e x _ _ h1 (hb1 (upd x c l))) h3) h4

/-- **the scan costs at most (B + 2) |l| + 1 steps.** -/
theorem stepsB_le (B : Nat) (hB : forall b x, nb b x <= B) :
    forall (l : List Bool) (x : Nat -> List Bool), stepsB c nb fb l x <= (B + 2) * l.length + 1
  | [], _ => Nat.le_refl 1
  | b :: l, x => by
    show ((1 + nb b (upd x c l)) + 1) + stepsB c nb fb l (fb b (upd x c l)) <= (B + 2) * (l.length + 1) + 1
    have h1 : (1 + nb b (upd x c l)) + 1 <= B + 2 := by
      rw [Nat.add_comm 1 (nb b (upd x c l)), Nat.add_assoc]
      exact Nat.add_le_add_right (hB _ _) 2
    have h2 := stepsB_le B hB l (fb b (upd x c l))
    have e : (B + 2) * (l.length + 1) + 1 = (B + 2) + ((B + 2) * l.length + 1) := by
      generalize l.length = L
      lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2

end Found.Pnp3358

#print axioms Found.Pnp3358.loopB_run
#print axioms Found.Pnp3358.stepsB_le
