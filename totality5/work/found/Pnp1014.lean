/-
  T330 piece 1014. found/Pnp1014 -- clearing registers within a step bound (route (a)-2, route R1,
  the time count (viii): the clear blocks of the universal check, which end every record body,
  take one step per bit plus one per register; with each cleared register at most S bits, n
  clears take at most n (S + 1) steps).

  clrs_runB: clrs_run (Pnp880) with N <= n * (S + 1). clrL_runB: the same for a list of distinct
  registers (Pnp928).
    * clrs_runB, clrL_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp928
import found.Pnp1013

namespace Found.Pnp1014

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp831 (beq_symm)
open Found.Pnp849 (Fresh nthN)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp879 (Avoid)
open Found.Pnp880 (ClrsAt)

theorem clrs_runB (xs : List (List Bool)) (q : List IIns) (S : Nat) :
    forall (n : Nat) (o : Nat) (cs : Nat -> Nat) (x : Nat -> List Bool), ClrsAt q o cs n ->
      (forall m m', m < n -> m' < n -> m' < m -> Nat.beq (cs m) (cs m') = false) ->
      (forall m, m < n -> (x (cs m)).length <= S) ->
      Exists fun N => Exists fun y => N <= n * (S + 1) /\ IRuns xs q N o x (o + n) y /\
        (forall m, m < n -> y (cs m) = []) /\ forall r, Fresh cs r n -> y r = x r
  | 0, o, _, x, _, _, _ => ⟨0, x, Nat.zero_le _, ⟨rfl, fun _ => rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, o, cs, x, hC, hd, hS => by
    obtain ⟨y1, R1, c1, k1⟩ := clr_run xs q o (cs 0) (o + 0 + 1) (hC 0 (Nat.succ_pos n)) (x (cs 0)) x rfl
    let cs' : Nat -> Nat := fun m => cs (m + 1)
    have hC' : ClrsAt q (o + 1) cs' n := fun m hm => by
      have := hC (m + 1) (Nat.succ_lt_succ hm)
      have e : o + (m + 1) = o + 1 + m := by rw [Nat.add_comm m 1, Nat.add_assoc]
      rw [e] at this
      exact this
    have hd' : forall m m', m < n -> m' < n -> m' < m -> Nat.beq (cs' m) (cs' m') = false :=
      fun m m' hm hm' hl => hd (m + 1) (m' + 1) (Nat.succ_lt_succ hm) (Nat.succ_lt_succ hm') (Nat.succ_lt_succ hl)
    have fr0 : Fresh cs' (cs 0) n := fun m hm =>
      beq_symm _ _ (hd (m + 1) 0 (Nat.succ_lt_succ hm) (Nat.succ_pos _) (Nat.succ_pos m))
    have hS' : forall m, m < n -> (y1 (cs' m)).length <= S := fun m hm => by
      rw [k1 (cs' m) (hd (m + 1) 0 (Nat.succ_lt_succ hm) (Nat.succ_pos _) (Nat.succ_pos m))]
      exact hS (m + 1) (Nat.succ_lt_succ hm)
    obtain ⟨N2, y, b2, R2, c2, k2⟩ := clrs_runB xs q S n (o + 1) cs' y1 hC' hd' hS'
    have e1 : o + 1 + n = o + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
    rw [e1] at R2
    refine ⟨_, y, ?_, iruns_seq xs q _ _ o (o + 0 + 1) _ x y1 y R1 R2, ?_, ?_⟩
    · rw [Nat.succ_mul, Nat.add_comm (n * (S + 1)) (S + 1)]
      exact Nat.add_le_add (Nat.succ_le_succ (hS 0 (Nat.succ_pos n))) b2
    · intro m hm
      cases m with
      | zero => rw [k2 (cs 0) fr0]; exact c1
      | succ m => exact c2 m (Nat.lt_of_succ_lt_succ hm)
    · intro r fr
      rw [k2 r (fun m hm => fr (m + 1) (Nat.succ_lt_succ hm))]
      exact k1 r (fr 0 (Nat.succ_pos _))

theorem clrL_runB (xs : List (List Bool)) (q : List IIns) (o S : Nat) (l : List Nat) (hC : ClrsAt q o (nthN l) l.length)
    (hd : Found.Pnp928.ndB l = true) (x : Nat -> List Bool) (hS : forall m, m < l.length -> (x (nthN l m)).length <= S) :
    Exists fun N => Exists fun y => N <= l.length * (S + 1) /\ IRuns xs q N o x (o + l.length) y /\
      (forall m, m < l.length -> y (nthN l m) = []) /\ forall r, Avoid r l -> y r = x r := by
  obtain ⟨N, y, b, R, c, k⟩ := clrs_runB xs q S l.length o (nthN l) x hC
    (fun m m' hm hm' hl => Found.Pnp928.ndB_hd l m m' hd hm hm' hl) hS
  exact ⟨N, y, b, R, c, fun r hr => k r (Found.Pnp928.avoid_fresh r l hr)⟩

end Found.Pnp1014

#print axioms Found.Pnp1014.clrs_runB
#print axioms Found.Pnp1014.clrL_runB
