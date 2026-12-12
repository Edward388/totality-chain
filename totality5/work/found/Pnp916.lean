/-
  T330 piece 916. found/Pnp916 -- the time of the record check (route (a)-2, route R1: the three
  stages of Pnp909 with step bounds: the pc stage at most c1 steps, each register pass at most cp
  steps (as Pnp912/Pnp915 give for a record loop), the acceptance test at most c3 steps; then the
  check stops at Acc or Bad within c1 + K (cp + 2) + 1 + c3 steps).

  check_time: with Boolean tests pb, fl r, ab, the machine reaches Acc (when all hold) or Bad (when
  one fails) within the bound.
    * add_bound, check_time.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp915
import found.Pnp909

namespace Found.Pnp916

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp904 (RecLoop)
open Found.Pnp906 (allB allB_true allB_false first_bad)

theorem add_bound (a b c A B C : Nat) (ha : a <= A) (hb : b <= B) (hc : c <= C) : a + b + c <= A + B + C :=
  Nat.add_le_add (Nat.add_le_add ha hb) hc

section
variable (xs : List (List Bool)) (q : List IIns) (o1 o2 o3 Acc Bad E K Kc c1 cp c3 : Nat)
  (pb ab : Bool) (fl : Nat -> Bool)
  (I2 : Nat -> (Nat -> List Bool) -> Prop) (I3 : (Nat -> List Bool) -> Prop)
  (s1a : forall x, pb = true -> Exists fun N => Exists fun y => N <= c1 /\ IRuns xs q N o1 x o2 y /\ I2 0 y /\
    y Kc = trs K)
  (s1b : forall x, (pb = true -> False) -> Exists fun N => Exists fun y => N <= c1 /\ IRuns xs q N o1 x Bad y)
  (hK : forall t x x', I2 t x -> (forall i, Nat.beq i Kc = false -> x' i = x i) -> I2 t x')
  (s2a : forall t x, t < K -> I2 t x -> fl t = true ->
    Exists fun N => Exists fun y => N <= cp /\ IRuns xs q N (o2 + 1) x E y /\ I2 (t + 1) y /\ y Kc = x Kc)
  (s2b : forall t x, t < K -> I2 t x -> (fl t = true -> False) ->
    Exists fun N => Exists fun y => N <= cp /\ IRuns xs q N (o2 + 1) x Bad y)
  (s2c : forall x, I2 K x -> I3 x)
  (s3a : forall x, I3 x -> ab = true -> Exists fun N => Exists fun y => N <= c3 /\ IRuns xs q N o3 x Acc y)
  (s3b : forall x, I3 x -> (ab = true -> False) -> Exists fun N => Exists fun y => N <= c3 /\ IRuns xs q N o3 x Bad y)

include s1a s1b hK s2a s2b s2c s3a s3b in
theorem check_time (h : RecLoop q o2 Kc o3 E) (x : Nat -> List Bool) :
    Exists fun N => Exists fun y => N <= c1 + (K * (cp + 2) + 1) + c3 /\
      ((IRuns xs q N o1 x Acc y /\ pb = true /\ (forall r, r < K -> fl r = true) /\ ab = true) \/
       IRuns xs q N o1 x Bad y) := by
  cases ep : pb with
  | false =>
    obtain ⟨N, y, c, R⟩ := s1b x (fun hh => by rw [ep] at hh; cases hh)
    exact ⟨N, y, Nat.le_trans c (Nat.le_trans (Nat.le_add_right c1 _) (Nat.le_add_right _ c3)), Or.inr R⟩
  | true =>
    obtain ⟨N1, y1, c1', R1, i1, k1⟩ := s1a x ep
    cases ef : allB fl K with
    | false =>
      obtain ⟨t0, h0, h1, h2⟩ := first_bad fl K (allB_false fl K ef)
      obtain ⟨N2, y2, c2, R2⟩ := Found.Pnp915.recloop_rej_cost xs q o2 Kc o3 E Bad K cp I2 (fun t => fl t = true) hK s2a s2b
        h t0 h0 (fun hh => by rw [hh] at h1; cases h1) K 0 y1 (Nat.zero_add K) (Nat.zero_le t0) i1 k1 (fun t _ ht => h2 t ht)
      exact ⟨_, y2, Nat.le_trans (Nat.add_le_add c1' c2) (Nat.le_add_right _ c3),
        Or.inr (iruns_seq xs q N1 N2 o1 o2 Bad x y1 y2 R1 R2)⟩
    | true =>
      obtain ⟨N2, y2, c2, R2, i2⟩ := Found.Pnp912.recloop_cost xs q o2 Kc o3 E K cp I2 (fun t => fl t = true) hK s2a h K 0 y1
        (Nat.zero_add K) i1 k1 (fun t _ ht => allB_true fl K ef t ht)
      cases ea : ab with
      | false =>
        obtain ⟨N3, y3, c3', R3⟩ := s3b y2 (s2c y2 i2) (fun hh => by rw [ea] at hh; cases hh)
        exact ⟨_, y3, add_bound _ _ _ _ _ _ c1' c2 c3',
          Or.inr (iruns_seq xs q _ N3 o1 o3 Bad x y2 y3 (iruns_seq xs q N1 N2 o1 o2 o3 x y1 y2 R1 R2) R3)⟩
      | true =>
        obtain ⟨N3, y3, c3', R3⟩ := s3a y2 (s2c y2 i2) ea
        exact ⟨_, y3, add_bound _ _ _ _ _ _ c1' c2 c3',
          Or.inl ⟨iruns_seq xs q _ N3 o1 o3 Acc x y2 y3 (iruns_seq xs q N1 N2 o1 o2 o3 x y1 y2 R1 R2) R3,
            rfl, allB_true fl K ef, rfl⟩⟩

end

end Found.Pnp916

#print axioms Found.Pnp916.add_bound
#print axioms Found.Pnp916.check_time
