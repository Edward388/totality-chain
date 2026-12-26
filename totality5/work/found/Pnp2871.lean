/-
  T330 piece 2871. found/Pnp2871 -- cell 3, step C2b-2: a scan over a register costs linear time.
  Pnp22.loop_run runs a body once per bit of a counter register c, popping one bit per round, in
  steps c nb f l x = sum of (body steps + 2) + 1. If every body run takes at most b steps, the whole loop over a
  register of length L takes at most (b + 2) L + 1 steps (steps_le), and with an exact body cost b it takes exactly
  (b + 2) L + 1 (steps_eq). So a pass over a table of 2^{n'} entries costs O(2^{n'}) steps, with no polynomial fuel.
    * steps_le, steps_eq, scan_run.
  CIC dependence: none.
-/
import found.Pnp22
import lib.Semi
namespace Found.Pnp2871
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI)
open Found.Pnp21 (Runs)
open Found.Pnp22 (steps iter loop_run)

theorem steps_le (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) (b : Nat)
    (hb : forall x, nb x <= b) : forall (l : List Bool) (x : Nat -> List Bool), steps c nb f l x <= (b + 2) * l.length + 1
  | [], _ => Nat.le_refl 1
  | _ :: l, x => by
    show ((1 + nb (upd x c l)) + 1) + steps c nb f l (f (upd x c l)) <= (b + 2) * (l.length + 1) + 1
    have h1 : (1 + nb (upd x c l)) + 1 <= b + 2 := by
      rw [Nat.add_comm 1 (nb (upd x c l)), Nat.add_assoc]
      exact Nat.add_le_add_right (hb _) 2
    have h2 := steps_le c nb f b hb l (f (upd x c l))
    have e : (b + 2) * (l.length + 1) + 1 = (b + 2) + ((b + 2) * l.length + 1) := by
      generalize l.length = L
      lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2

theorem steps_eq (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) (b : Nat)
    (hb : forall x, nb x = b) : forall (l : List Bool) (x : Nat -> List Bool), steps c nb f l x = (b + 2) * l.length + 1
  | [], _ => rfl
  | _ :: l, x => by
    show ((1 + nb (upd x c l)) + 1) + steps c nb f l (f (upd x c l)) = (b + 2) * (l.length + 1) + 1
    rw [hb, steps_eq c nb f b hb l (f (upd x c l))]
    generalize l.length = L
    lib_nat

/-- **A scan: the loop over a register of length L in at most (b + 2) L + 1 steps.** -/
theorem scan_run (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool))
    (prog : List Ins) (o bl ex b : Nat)
    (hpop : nthI prog o = some (.pop c ex (o + 1) (o + 1)))
    (hjmp : nthI prog (o + 1 + bl) = some (.jmp o))
    (hbody : forall x, Runs prog (nb x) (o + 1) x (o + 1 + bl) (f x))
    (hkeep : forall x, f x c = x c) (hb : forall x, nb x <= b) (l : List Bool) (x : Nat -> List Bool) (hx : x c = l) :
    Exists fun n => n <= (b + 2) * l.length + 1 /\ Runs prog n o x ex (iter c f l x) :=
  ⟨steps c nb f l x, steps_le c nb f b hb l x, loop_run c nb f prog o bl ex hpop hjmp hbody hkeep l x hx⟩

end Found.Pnp2871

#print axioms Found.Pnp2871.steps_le
#print axioms Found.Pnp2871.steps_eq
#print axioms Found.Pnp2871.scan_run
