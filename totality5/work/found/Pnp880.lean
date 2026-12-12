/-
  T330 piece 880. found/Pnp880 -- emptying a row of registers (route (a)-2, route R1: after the
  expected next pc is set, the field registers cs 0, ..., cs (n - 1) and the pc register are
  emptied so that the next step starts from empty work registers).

  ClrsAt q o cs n: for m < n the emptying loop of Pnp861 on cs m at o + m with exit o + m + 1. If
  the cs m are distinct, the run from o reaches o + n with every cs m empty (m < n) and every
  register outside them kept (clrs_run).
    * ClrsAt; clrs_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp861
import found.Pnp849

namespace Found.Pnp880

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp831 (beq_symm)
open Found.Pnp849 (Fresh)
open Found.Pnp861 (ClrAt clr_run)

def ClrsAt (q : List IIns) (o : Nat) (cs : Nat -> Nat) (n : Nat) : Prop :=
  forall m, m < n -> ClrAt q (o + m) (cs m) (o + m + 1)

theorem clrs_run (xs : List (List Bool)) (q : List IIns) :
    forall (n : Nat) (o : Nat) (cs : Nat -> Nat) (x : Nat -> List Bool), ClrsAt q o cs n ->
      (forall m m', m < n -> m' < n -> m' < m -> Nat.beq (cs m) (cs m') = false) ->
      Exists fun N => Exists fun y => IRuns xs q N o x (o + n) y /\ (forall m, m < n -> y (cs m) = []) /\
        forall r, Fresh cs r n -> y r = x r
  | 0, o, _, x, _, _ => ⟨0, x, ⟨rfl, fun _ => rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, o, cs, x, hC, hd => by
    obtain ⟨y1, R1, c1, k1⟩ := clr_run xs q o (cs 0) (o + 0 + 1) (hC 0 (Nat.succ_pos n)) (x (cs 0)) x rfl
    let cs' : Nat -> Nat := fun m => cs (m + 1)
    have hC' : ClrsAt q (o + 1) cs' n := fun m hm => by
      have := hC (m + 1) (Nat.succ_lt_succ hm)
      have e : o + (m + 1) = o + 1 + m := by rw [Nat.add_comm m 1, Nat.add_assoc]
      rw [e] at this
      exact this
    have hd' : forall m m', m < n -> m' < n -> m' < m -> Nat.beq (cs' m) (cs' m') = false :=
      fun m m' hm hm' hl => hd (m + 1) (m' + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hm') (Nat.succ_lt_succ hl)
    obtain ⟨N2, y, R2, c2, k2⟩ := clrs_run xs q n (o + 1) cs' y1 hC' hd'
    have e1 : o + 1 + n = o + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
    rw [e1] at R2
    have fr0 : Fresh cs' (cs 0) n := fun m hm =>
      beq_symm _ _ (hd (m + 1) 0 (Nat.succ_lt_succ hm) (Nat.succ_pos _) (Nat.succ_pos m))
    refine ⟨_, y, iruns_seq xs q _ _ o (o + 0 + 1) _ x y1 y R1 R2, ?_, ?_⟩
    · intro m hm
      cases m with
      | zero => rw [k2 (cs 0) fr0]; exact c1
      | succ m => exact c2 m (Nat.lt_of_succ_lt_succ hm)
    · intro r fr
      rw [k2 r (fun m hm => fr (m + 1) (Nat.succ_lt_succ hm))]
      exact k1 r (fr 0 (Nat.succ_pos _))

end Found.Pnp880

#print axioms Found.Pnp880.clrs_run
