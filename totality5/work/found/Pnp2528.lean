/-
  T330 piece 2528. found/Pnp2528 -- W37 attack (pp), step 2: substitutions of variables in F_3 character sums.
  Walls avoided: as Pnp2526 (W53, bounded bottom fan-in; Tardos-Barrington 1998, original checked). Their strict
  restrictions (Definition 4) set some variables to constants and identify groups of variables; here a substitution
  sigma sends each of the first n variables to a constant (inl b) or to a new variable (inr j), and xs sigma y is the
  resulting input. A character chi_T becomes a constant times a character chi_T' in the new variables (subC, ev_sub):
  constants contribute their signs, and a new variable j appears in T' exactly when an odd number of variables of T go
  to j. So a character sum stays a character sum of the same length (subL, sum_sub), and the number of variables of
  each character does not grow (cnt_sub): the degree never increases. A character with fewer than n variables misses
  one (low_of_cnt), which feeds Pnp2526.
    * sv, xs, shS, stepC, subC, cnt, z_swap, ev_sub, subL, sum_sub, len_subL, cnt_xor, cnt_ind, cnt_nil, cnt_sub,
      low_of_cnt.
  CIC dependence: none.
-/
import found.Pnp2526
import lib.Semi
namespace Found.Pnp2528
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (xorS)
open Found.Pnp2468 (pm chiF chiF_xor chiF_ind ind shx)
open Found.Pnp2469 (sumF)

def sv (y : Nat -> Bool) : Sum Bool Nat -> Bool
  | .inl b => b
  | .inr j => y j

/-- The input after the substitution sigma. -/
def xs (s : Nat -> Sum Bool Nat) (y : Nat -> Bool) (i : Nat) : Bool := sv y (s i)

def shS (s : Nat -> Sum Bool Nat) (i : Nat) : Sum Bool Nat := s (i + 1)

def stepC : Sum Bool Nat -> Prod Z3 (Nat -> Bool) -> Prod Z3 (Nat -> Bool)
  | .inl b, r => (zmul (pm b) r.1, r.2)
  | .inr j, r => (r.1, xorS (ind j) r.2)

/-- The image of chi_T under sigma: a sign and a character in the new variables. -/
def subC : Nat -> (Nat -> Sum Bool Nat) -> (Nat -> Bool) -> Prod Z3 (Nat -> Bool)
  | 0, _, _ => (a1, fun _ => false)
  | n + 1, s, T => cond (T 0) (stepC (s 0) (subC n (shS s) (sh T))) (subC n (shS s) (sh T))

/-- The number of variables below n in T. -/
def cnt : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, T => cond (T 0) 1 0 + cnt n (sh T)

theorem z_swap : forall a b c : Z3, zmul a (zmul b c) = zmul b (zmul a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- **A substituted character is a sign times a character in the new variables.** -/
theorem ev_sub (n' : Nat) (y : Nat -> Bool) : forall (n : Nat) (s : Nat -> Sum Bool Nat) (T : Nat -> Bool),
    (forall i j, i < n -> s i = Sum.inr j -> j < n') ->
    chiF n T (xs s y) = zmul (subC n s T).1 (chiF n' (subC n s T).2 y)
  | 0, _, _, _ => by
    show a1 = zmul a1 (chiF n' (fun _ => false) y)
    rw [Found.Pnp2468.chiF_nil]; rfl
  | n + 1, s, T, hs => by
    have ih := ev_sub n' y n (shS s) (sh T) (fun i j hi e => hs (i + 1) j (Nat.succ_lt_succ hi) e)
    show zmul (cond (T 0) (pm (xs s y 0)) a1) (chiF n (sh T) (xs (shS s) y)) =
      zmul (cond (T 0) (stepC (s 0) (subC n (shS s) (sh T))) (subC n (shS s) (sh T))).1
        (chiF n' (cond (T 0) (stepC (s 0) (subC n (shS s) (sh T))) (subC n (shS s) (sh T))).2 y)
    rw [ih]
    cases T 0 with
    | false => rfl
    | true =>
      show zmul (pm (sv y (s 0))) (zmul (subC n (shS s) (sh T)).1 (chiF n' (subC n (shS s) (sh T)).2 y)) =
        zmul (stepC (s 0) (subC n (shS s) (sh T))).1 (chiF n' (stepC (s 0) (subC n (shS s) (sh T))).2 y)
      generalize e0 : s 0 = s0
      have hj : forall j, s0 = Sum.inr j -> j < n' := fun j e => hs 0 j (Nat.zero_lt_succ n) (e0.trans e)
      generalize subC n (shS s) (sh T) = r
      cases s0 with
      | inl b => exact Found.Pnp2466.z_mul_assoc _ _ _
      | inr j =>
        show zmul (pm (y j)) (zmul r.1 (chiF n' r.2 y)) = zmul r.1 (chiF n' (xorS (ind j) r.2) y)
        rw [chiF_xor, chiF_ind n' j y (hj j rfl), z_swap]

def subL (n : Nat) (s : Nat -> Sum Bool Nat) : List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | p :: L => (zmul p.1 (subC n s p.2).1, (subC n s p.2).2) :: subL n s L

theorem sum_sub (n n' : Nat) (s : Nat -> Sum Bool Nat) (y : Nat -> Bool) (hs : forall i j, i < n -> s i = Sum.inr j -> j < n') :
    forall L : List (Prod Z3 (Nat -> Bool)), sumF n L (xs s y) = sumF n' (subL n s L) y
  | [] => rfl
  | p :: L => by
    show zadd (zmul p.1 (chiF n p.2 (xs s y))) (sumF n L (xs s y)) =
      zadd (zmul (zmul p.1 (subC n s p.2).1) (chiF n' (subC n s p.2).2 y)) (sumF n' (subL n s L) y)
    rw [ev_sub n' y n s p.2 hs, sum_sub n n' s y hs L, Found.Pnp2466.z_mul_assoc]

theorem len_subL (n : Nat) (s : Nat -> Sum Bool Nat) : forall L : List (Prod Z3 (Nat -> Bool)),
    (subL n s L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_subL n s L)

theorem cnt_xor : forall (m : Nat) (A B : Nat -> Bool), cnt m (xorS A B) <= cnt m A + cnt m B
  | 0, _, _ => Nat.le_refl 0
  | m + 1, A, B => by
    show cond (xor (A 0) (B 0)) 1 0 + cnt m (xorS (sh A) (sh B)) <=
      (cond (A 0) 1 0 + cnt m (sh A)) + (cond (B 0) 1 0 + cnt m (sh B))
    have ih := cnt_xor m (sh A) (sh B)
    have e : (cond (A 0) 1 0 + cnt m (sh A)) + (cond (B 0) 1 0 + cnt m (sh B)) =
        (cond (A 0) 1 0 + cond (B 0) 1 0) + (cnt m (sh A) + cnt m (sh B)) := by
      generalize cond (A 0) 1 0 = p; generalize cond (B 0) 1 0 = q
      generalize cnt m (sh A) = u; generalize cnt m (sh B) = v; lib_nat
    rw [e]
    apply Nat.add_le_add _ ih
    cases A 0 <;> cases B 0 <;> (first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _)

theorem cnt_nil : forall m : Nat, cnt m (fun _ => false) = 0
  | 0 => rfl
  | m + 1 => by show 0 + cnt m (fun _ => false) = 0; rw [cnt_nil m]

theorem cnt_ind : forall (m j : Nat), cnt m (ind j) <= 1
  | 0, _ => Nat.zero_le 1
  | m + 1, 0 => by
    show cond (Nat.beq 0 0) 1 0 + cnt m (sh (ind 0)) <= 1
    have e : cnt m (sh (ind 0)) = 0 := by
      have q : cnt m (sh (ind 0)) = cnt m (fun _ => false) := rfl
      rw [q, cnt_nil]
    rw [e]; exact Nat.le_refl 1
  | m + 1, j + 1 => by
    show cond (Nat.beq 0 (j + 1)) 1 0 + cnt m (sh (ind (j + 1))) <= 1
    have q : cnt m (sh (ind (j + 1))) = cnt m (ind j) := rfl
    rw [q]
    show 0 + cnt m (ind j) <= 1
    rw [Nat.zero_add]; exact cnt_ind m j

/-- **Substitution never raises the number of variables of a character.** -/
theorem cnt_sub (n' : Nat) : forall (n : Nat) (s : Nat -> Sum Bool Nat) (T : Nat -> Bool),
    cnt n' (subC n s T).2 <= cnt n T
  | 0, _, _ => by show cnt n' (fun _ => false) <= 0; rw [cnt_nil]; exact Nat.le_refl 0
  | n + 1, s, T => by
    have ih := cnt_sub n' n (shS s) (sh T)
    show cnt n' (cond (T 0) (stepC (s 0) (subC n (shS s) (sh T))) (subC n (shS s) (sh T))).2 <=
      cond (T 0) 1 0 + cnt n (sh T)
    cases T 0 with
    | false => show _ <= 0 + cnt n (sh T); rw [Nat.zero_add]; exact ih
    | true =>
      show cnt n' (stepC (s 0) (subC n (shS s) (sh T))).2 <= 1 + cnt n (sh T)
      cases s 0 with
      | inl b => exact Nat.le_trans ih (Nat.le_add_left _ 1)
      | inr j =>
        show cnt n' (xorS (ind j) (subC n (shS s) (sh T)).2) <= 1 + cnt n (sh T)
        exact Nat.le_trans (cnt_xor n' _ _) (Nat.add_le_add (cnt_ind n' j) ih)

/-- A character with fewer than n variables misses a variable below n. -/
theorem low_of_cnt : forall (n : Nat) (T : Nat -> Bool), cnt n T < n -> Found.Pnp2526.Low n T
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, T, h => by
    cases h0 : T 0 with
    | false => exact ⟨0, Nat.zero_lt_succ n, h0⟩
    | true =>
      have h' : 1 + cnt n (sh T) < n + 1 := by
        have q : cond (T 0) 1 0 + cnt n (sh T) < n + 1 := h
        rw [h0] at q; exact q
      have h2 : cnt n (sh T) < n := by
        rw [Nat.add_comm] at h'; exact Nat.lt_of_succ_lt_succ h'
      have ⟨i, hi, hs⟩ := low_of_cnt n (sh T) h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, hs⟩

end Found.Pnp2528

#print axioms Found.Pnp2528.z_swap
#print axioms Found.Pnp2528.ev_sub
#print axioms Found.Pnp2528.sum_sub
#print axioms Found.Pnp2528.len_subL
#print axioms Found.Pnp2528.cnt_xor
#print axioms Found.Pnp2528.cnt_nil
#print axioms Found.Pnp2528.cnt_ind
#print axioms Found.Pnp2528.cnt_sub
#print axioms Found.Pnp2528.low_of_cnt
