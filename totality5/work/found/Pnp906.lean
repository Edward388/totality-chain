/-
  T330 piece 906. found/Pnp906 -- the register pass as a record loop (route (a)-2, route R1: the
  loop of Pnp904 with a body that replays the effect of record t on the stack S and checks it as
  Pnp828.stepE decides the flag of passE).

  first_bad: if a Boolean test fails somewhere below T, it fails at a first place t0. For a body
  that, from S = repE x0 ef r t (and a side invariant P t), on stepE true reaches E with
  S = repE x0 ef r (t + 1), and on stepE false reaches Bad, the loop from record 0 reaches Done when
  the flag of passE after T steps is true (pass_acc) and Bad when it is false (pass_rej).
    * allB; and_tt, allB_true, allB_false, first_bad, pass_acc, pass_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp904
import found.Pnp828

namespace Found.Pnp906

open Found.Pnp774 (IIns)
open Found.Pnp786 (Ev)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp825 (Eff repE)
open Found.Pnp828 (stepE passE passE_flag)
open Found.Pnp904 (RecLoop recloop_acc recloop_rej)

def allB (g : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | T + 1 => allB g T && g T

theorem and_tt (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem allB_true (g : Nat -> Bool) : forall T, allB g T = true -> forall t, t < T -> g t = true
  | 0, _, t, h => absurd h (Nat.not_lt_zero t)
  | T + 1, h, t, ht => by
    have hh := and_tt _ _ h
    cases Nat.lt_or_ge t T with
    | inl lt => exact allB_true g T hh.1 t lt
    | inr ge =>
      have e : t = T := Nat.le_antisymm (Nat.le_of_lt_succ ht) ge
      rw [e]; exact hh.2

theorem allB_false (g : Nat -> Bool) : forall T, allB g T = false -> Exists fun t => t < T /\ g t = false
  | 0, h => by cases h
  | T + 1, h => by
    cases e : allB g T with
    | false =>
      obtain ⟨t, ht, hg⟩ := allB_false g T e
      exact ⟨t, Nat.lt_succ_of_lt ht, hg⟩
    | true =>
      have h' : (true && g T) = false := by
        have h2 : (allB g T && g T) = false := h
        rw [e] at h2; exact h2
      exact ⟨T, Nat.lt_succ_self T, h'⟩

theorem first_bad (g : Nat -> Bool) : forall T : Nat, (Exists fun t => t < T /\ g t = false) ->
    Exists fun t0 => t0 < T /\ g t0 = false /\ forall t, t < t0 -> g t = true
  | 0, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | T + 1, ⟨t, ht, hg⟩ => by
    cases e : allB g T with
    | false =>
      obtain ⟨t0, h0, h1, h2⟩ := first_bad g T (allB_false g T e)
      exact ⟨t0, Nat.lt_succ_of_lt h0, h1, h2⟩
    | true =>
      have all := allB_true g T e
      cases Nat.lt_or_ge t T with
      | inl lt => rw [all t lt] at hg; cases hg
      | inr ge =>
        have et : t = T := Nat.le_antisymm (Nat.le_of_lt_succ ht) ge
        rw [et] at hg
        exact ⟨T, Nat.lt_succ_self T, hg, all⟩

section
variable (xs : List (List Bool)) (q : List IIns) (o K Done E Bad T : Nat) (S r : Nat)
  (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff)
  (P : Nat -> (Nat -> List Bool) -> Prop)
  (hK : forall t x x', P t x -> (forall i, Nat.beq i K = false -> x' i = x i) -> P t x')
  (hSK : Nat.beq S K = false)
  (hg : forall t x, t < T -> P t x -> x S = repE x0 ef r t -> stepE xs lg ef r t (x S) = true ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x E y /\ (P (t + 1) y /\ y S = repE x0 ef r (t + 1)) /\
      y K = x K)
  (hb : forall t x, t < T -> P t x -> x S = repE x0 ef r t -> (stepE xs lg ef r t (x S) = true -> False) ->
    Exists fun N => Exists fun y => IRuns xs q N (o + 1) x Bad y)

include hK hSK hg in
theorem pass_acc (h : RecLoop q o K Done E) (x : Nat -> List Bool) (hP : P 0 x) (hS : x S = x0 r)
    (hk : x K = trs T) (hf : (passE xs x0 lg ef r T).2 = true) :
    Exists fun N => Exists fun y => IRuns xs q N o x Done y /\ P T y /\ y S = repE x0 ef r T :=
  match recloop_acc xs q o K Done E T (fun t x => P t x /\ x S = repE x0 ef r t)
      (fun t => stepE xs lg ef r t (repE x0 ef r t) = true)
      (fun t x x' hi hx => ⟨hK t x x' hi.1 hx, (hx S hSK).trans hi.2⟩)
      (fun t x ht hi hG => hg t x ht hi.1 hi.2 (by rw [hi.2]; exact hG)) h T 0 x (Nat.zero_add T) ⟨hP, hS⟩ hk
      (fun t _ ht => (passE_flag xs x0 lg ef r T).1 hf t ht) with
  | ⟨N, y, R, hi⟩ => ⟨N, y, R, hi.1, hi.2⟩

include hK hSK hg hb in
theorem pass_rej (h : RecLoop q o K Done E) (x : Nat -> List Bool) (hP : P 0 x) (hS : x S = x0 r)
    (hk : x K = trs T) (hf : (passE xs x0 lg ef r T).2 = false) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  have ex : Exists fun t => t < T /\ stepE xs lg ef r t (repE x0 ef r t) = false := by
    cases e : allB (fun t => stepE xs lg ef r t (repE x0 ef r t)) T with
    | false => exact allB_false _ T e
    | true =>
      have := (passE_flag xs x0 lg ef r T).2 (allB_true _ T e)
      rw [hf] at this; cases this
  obtain ⟨t0, h0, h1, h2⟩ := first_bad _ T ex
  exact recloop_rej xs q o K Done E Bad T (fun t x => P t x /\ x S = repE x0 ef r t)
    (fun t => stepE xs lg ef r t (repE x0 ef r t) = true)
    (fun t x x' hi hx => ⟨hK t x x' hi.1 hx, (hx S hSK).trans hi.2⟩)
    (fun t x ht hi hG => hg t x ht hi.1 hi.2 (by rw [hi.2]; exact hG))
    (fun t x ht hi hn => hb t x ht hi.1 hi.2 (fun hh => hn (by rw [← hi.2]; exact hh)))
    h t0 h0 (fun hh => by rw [hh] at h1; cases h1) T 0 x (Nat.zero_add T) (Nat.zero_le t0) ⟨hP, hS⟩ hk
    (fun t _ ht => h2 t ht)

end

end Found.Pnp906

#print axioms Found.Pnp906.and_tt
#print axioms Found.Pnp906.allB_true
#print axioms Found.Pnp906.allB_false
#print axioms Found.Pnp906.first_bad
#print axioms Found.Pnp906.pass_acc
#print axioms Found.Pnp906.pass_rej
