/-
  T330 piece 2907. found/Pnp2907 -- cell 3, step C2c-7a: registers a program never names, and two small loops.
  touchL r P is true when some instruction of P pushes or pops register r. If it is false, every run of P leaves
  register r as it was (run_keep, runsI_keep): one statement instead of a frame clause in every run lemma. Two loops
  used to join programs: a single instruction pop r (o + 1) o o empties register r (clr_run); three instructions
  pop s, push d b, jmp move register s onto d as |s| copies of b (fill_run).
    * touchI, touchL, or_false_l, or_false_r, touch_nth, step_keep, run_keep, runsI_keep, clr_run, rep_snoc,
      fill_run.
  CIC dependence: none.
-/
import found.Pnp2879
namespace Found.Pnp2907
set_option autoImplicit false
open Found.Pnp20 (Ins Cfg upd nthI exec step run popTo upd_same upd_other)
open Found.Pnp21 (Runs)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2869 (rep)

/-- instruction ins names register r. -/
def touchI (r : Nat) : Ins -> Bool
  | .push s _ => Nat.beq r s
  | .pop s _ _ _ => Nat.beq r s
  | .jmp _ => false

def touchL (r : Nat) : List Ins -> Bool
  | [] => false
  | i :: p => touchI r i || touchL r p

theorem or_false_l : forall (a b : Bool), (a || b) = false -> a = false
  | false, _, _ => rfl
  | true, _, h => Bool.noConfusion h

theorem or_false_r : forall (a b : Bool), (a || b) = false -> b = false
  | false, _, h => h
  | true, _, h => Bool.noConfusion h

theorem touch_nth (r : Nat) : forall (P : List Ins) (i : Nat) (ins : Ins), touchL r P = false ->
    nthI P i = some ins -> touchI r ins = false
  | [], _, _, _, h => nomatch h
  | a :: _, 0, ins, ht, h => by
    have e : a = ins := Option.some.inj h
    rw [← e]
    exact or_false_l _ _ ht
  | a :: p, i + 1, ins, ht, h => touch_nth r p i ins (or_false_r (touchI r a) _ ht) h

theorem step_keep (r : Nat) (P : List Ins) (hP : touchL r P = false) (c : Cfg) : (step P c).regs r = c.regs r := by
  show (exec c (nthI P c.pc)).regs r = c.regs r
  cases hn : nthI P c.pc with
  | none => rfl
  | some ins =>
    have ht := touch_nth r P c.pc ins hP hn
    cases ins with
    | push s b => exact upd_other c.regs s r _ ht
    | jmp l => rfl
    | pop s e z w =>
      show (popTo c s e z w (c.regs s)).regs r = c.regs r
      cases hv : c.regs s with
      | nil => rfl
      | cons b t =>
        cases b with
        | false => exact upd_other c.regs s r t ht
        | true => exact upd_other c.regs s r t ht

theorem run_keep (r : Nat) (P : List Ins) (hP : touchL r P = false) : forall (n : Nat) (c : Cfg),
    (run P n c).regs r = c.regs r
  | 0, _ => rfl
  | n + 1, c => (run_keep r P hP n (step P c)).trans (step_keep r P hP c)

/-- **A register the program never names is kept by every run.** -/
theorem runsI_keep (r : Nat) (P : List Ins) (hP : touchL r P = false) (n o o' : Nat) (x y : Nat -> List Bool)
    (h : RunsI P n o x o' y) : y r = x r :=
  (h.1.2 r).symm.trans (run_keep r P hP n (Cfg.mk o x))

/-- **Emptying a register with one instruction.** -/
theorem clr_run (P : List Ins) (o r : Nat) (h : nthI P o = some (.pop r (o + 1) o o)) :
    forall (l : List Bool) (x : Nat -> List Bool), x r = l ->
    Exists fun y : Nat -> List Bool => RunsI P (l.length + 1) o x (o + 1) y /\ y r = [] /\
      (forall i, Nat.beq i r = false -> y i = x i)
  | [], x, hx => ⟨x, run1I_popE P o r (o + 1) o o h x hx, hx, fun _ _ => rfl⟩
  | b :: t, x, hx => by
    have s1 : RunsI P 1 o x o (upd x r t) := by
      cases b with
      | false => exact run1I_pop0 P o r (o + 1) o o h x t hx
      | true => exact run1I_pop1 P o r (o + 1) o o h x t hx
    have ⟨y, q, y0, yo⟩ := clr_run P o r h t (upd x r t) (upd_same x r t)
    have all := runsI_seq _ _ _ o o (o + 1) x _ y s1 q
    rw [Nat.add_comm 1 (t.length + 1)] at all
    exact ⟨y, all, y0, fun i hi => (yo i hi).trans (upd_other x r i t hi)⟩

theorem rep_snoc (b : Bool) (v : List Bool) : forall (n : Nat), rep n b ++ (b :: v) = b :: (rep n b ++ v)
  | 0 => rfl
  | n + 1 => congrArg (List.cons b) (rep_snoc b v n)

/-- **Moving a register onto another as copies of one bit.** -/
theorem fill_run (P : List Ins) (o s d : Nat) (b : Bool) (hsd : Nat.beq s d = false)
    (h0 : nthI P o = some (.pop s (o + 3) (o + 1) (o + 1))) (h1 : nthI P (o + 1) = some (.push d b))
    (h2 : nthI P (o + 1 + 1) = some (.jmp o)) :
    forall (l : List Bool) (x : Nat -> List Bool), x s = l ->
    Exists fun y : Nat -> List Bool => RunsI P (3 * l.length + 1) o x (o + 3) y /\ y s = [] /\
      y d = rep l.length b ++ x d /\ (forall i, Nat.beq i s = false -> Nat.beq i d = false -> y i = x i)
  | [], x, hx => ⟨x, run1I_popE P o s (o + 3) (o + 1) (o + 1) h0 x hx, hx, rfl, fun _ _ _ => rfl⟩
  | c :: t, x, hx => by
    have s1 : RunsI P 1 o x (o + 1) (upd x s t) := by
      cases c with
      | false => exact run1I_pop0 P o s (o + 3) (o + 1) (o + 1) h0 x t hx
      | true => exact run1I_pop1 P o s (o + 3) (o + 1) (o + 1) h0 x t hx
    let x1 := upd x s t
    have s2 := run1I_push P (o + 1) d b h1 x1
    let x2 := upd x1 d (b :: x1 d)
    have s3 := run1I_jmp P (o + 1 + 1) o h2 x2
    have hds : Nat.beq d s = false := by
      cases e : Nat.beq d s with
      | false => rfl
      | true =>
        have q : d = s := Nat.eq_of_beq_eq_true e
        rw [q, Found.Pnp20.beq_refl'] at hsd
        exact Bool.noConfusion hsd
    have c2s : x2 s = t := by
      show upd x1 d _ s = t
      rw [upd_other _ d s _ hsd]
      exact upd_same x s t
    have c2d : x2 d = b :: x d := by
      show upd x1 d _ d = _
      rw [upd_same]
      show b :: upd x s t d = _
      rw [upd_other x s d t hds]
    have ⟨y, q, ys, yd, yo⟩ := fill_run P o s d b hsd h0 h1 h2 t x2 c2s
    have all := runsI_seq _ _ _ o o (o + 3) x x2 y (runsI_seq _ _ _ o (o + 1 + 1) o x x2 x2
      (runsI_seq _ 1 1 o (o + 1) (o + 1 + 1) x x1 x2 s1 s2) s3) q
    have e : 1 + 1 + 1 + (3 * t.length + 1) = 3 * (t.length + 1) + 1 := by
      rw [Nat.left_distrib, Nat.mul_one, Nat.add_comm (3 * t.length) 3, ← Nat.add_assoc]
    rw [e] at all
    refine ⟨y, all, ys, ?_, fun i is id => ?_⟩
    · rw [yd, c2d, rep_snoc]
      rfl
    · rw [yo i is id]
      show upd x1 d _ i = _
      rw [upd_other _ d i _ id]
      exact upd_other x s i t is

end Found.Pnp2907

#print axioms Found.Pnp2907.or_false_l
#print axioms Found.Pnp2907.or_false_r
#print axioms Found.Pnp2907.touch_nth
#print axioms Found.Pnp2907.step_keep
#print axioms Found.Pnp2907.run_keep
#print axioms Found.Pnp2907.runsI_keep
#print axioms Found.Pnp2907.clr_run
#print axioms Found.Pnp2907.rep_snoc
#print axioms Found.Pnp2907.fill_run
