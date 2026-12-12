/-
  T330 piece 907. found/Pnp907 -- the check of a run record as three stages (route (a)-2, route
  R1: the universal check of run_iff_passes, Pnp829: the pc stage (Pnp885/Pnp888), the register
  passes one after another (Pnp906, run in the loop of Pnp904 over r < K), and the acceptance test;
  the machine accepts the record exactly when all three hold).

  Stage specs as hypotheses: the pc stage from o1 reaches o2 when Pc holds and Bad otherwise; the
  register stage (a RecLoop over r < K with a body reaching E on flag r and Bad otherwise) from o2
  reaches o3 when all flags hold and Bad otherwise; the acceptance test from o3 reaches Acc when Ac
  holds and Bad otherwise. Then the machine from o1 reaches Acc when Pc, all flags and Ac hold
  (check_acc), and Bad when one of them fails (check_rej).
    * check_acc, check_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp906

namespace Found.Pnp907

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop recloop_acc recloop_rej)
open Found.Pnp906 (allB allB_true allB_false first_bad)

section
variable (xs : List (List Bool)) (q : List IIns) (o1 o2 o3 Acc Bad E K Kc : Nat)
  (Pc Ac : Prop) (fl : Nat -> Bool)
  (I2 : Nat -> (Nat -> List Bool) -> Prop) (I3 : (Nat -> List Bool) -> Prop)
  (s1a : forall x, Pc -> Exists fun N => Exists fun y => IRuns xs q N o1 x o2 y /\ I2 0 y /\ y Kc = trs K)
  (s1b : forall x, (Pc -> False) -> Exists fun N => Exists fun y => IRuns xs q N o1 x Bad y)
  (hK : forall t x x', I2 t x -> (forall i, Nat.beq i Kc = false -> x' i = x i) -> I2 t x')
  (s2a : forall t x, t < K -> I2 t x -> fl t = true ->
    Exists fun N => Exists fun y => IRuns xs q N (o2 + 1) x E y /\ I2 (t + 1) y /\ y Kc = x Kc)
  (s2b : forall t x, t < K -> I2 t x -> (fl t = true -> False) ->
    Exists fun N => Exists fun y => IRuns xs q N (o2 + 1) x Bad y)
  (s2c : forall x, I2 K x -> I3 x)
  (s3a : forall x, I3 x -> Ac -> Exists fun N => Exists fun y => IRuns xs q N o3 x Acc y)
  (s3b : forall x, I3 x -> (Ac -> False) -> Exists fun N => Exists fun y => IRuns xs q N o3 x Bad y)

include s1a hK s2a s2c s3a in
theorem check_acc (h : RecLoop q o2 Kc o3 E) (x : Nat -> List Bool) (hp : Pc)
    (hf : forall r, r < K -> fl r = true) (ha : Ac) :
    Exists fun N => Exists fun y => IRuns xs q N o1 x Acc y := by
  obtain ⟨N1, y1, R1, i1, k1⟩ := s1a x hp
  obtain ⟨N2, y2, R2, i2⟩ := recloop_acc xs q o2 Kc o3 E K I2 (fun t => fl t = true) hK s2a h K 0 y1
    (Nat.zero_add K) i1 k1 (fun t _ ht => hf t ht)
  obtain ⟨N3, y3, R3⟩ := s3a y2 (s2c y2 i2) ha
  exact ⟨_, y3, iruns_seq xs q _ N3 o1 o3 Acc x y2 y3 (iruns_seq xs q N1 N2 o1 o2 o3 x y1 y2 R1 R2) R3⟩

include s1a s1b hK s2a s2b s2c s3b in
theorem check_rej (h : RecLoop q o2 Kc o3 E) (x : Nat -> List Bool)
    (hbad : (Pc -> False) \/ (Pc /\ Exists fun r => r < K /\ fl r = false) \/
      (Pc /\ (forall r, r < K -> fl r = true) /\ (Ac -> False))) :
    Exists fun N => Exists fun y => IRuns xs q N o1 x Bad y := by
  cases hbad with
  | inl np => exact s1b x np
  | inr rest =>
    cases rest with
    | inl pe =>
      obtain ⟨hp, ex⟩ := pe
      obtain ⟨N1, y1, R1, i1, k1⟩ := s1a x hp
      obtain ⟨t0, h0, h1, h2⟩ := first_bad fl K ex
      obtain ⟨N2, y2, R2⟩ := recloop_rej xs q o2 Kc o3 E Bad K I2 (fun t => fl t = true) hK s2a s2b h t0 h0
        (fun hh => by rw [hh] at h1; cases h1) K 0 y1 (Nat.zero_add K) (Nat.zero_le t0) i1 k1 (fun t _ ht => h2 t ht)
      exact ⟨_, y2, iruns_seq xs q N1 N2 o1 o2 Bad x y1 y2 R1 R2⟩
    | inr all =>
      obtain ⟨hp, hf, na⟩ := all
      obtain ⟨N1, y1, R1, i1, k1⟩ := s1a x hp
      obtain ⟨N2, y2, R2, i2⟩ := recloop_acc xs q o2 Kc o3 E K I2 (fun t => fl t = true) hK s2a h K 0 y1
        (Nat.zero_add K) i1 k1 (fun t _ ht => hf t ht)
      obtain ⟨N3, y3, R3⟩ := s3b y2 (s2c y2 i2) na
      exact ⟨_, y3, iruns_seq xs q _ N3 o1 o3 Bad x y2 y3 (iruns_seq xs q N1 N2 o1 o2 o3 x y1 y2 R1 R2) R3⟩

end

end Found.Pnp907

#print axioms Found.Pnp907.check_acc
#print axioms Found.Pnp907.check_rej
