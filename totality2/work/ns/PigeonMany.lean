/-
  ns/PigeonMany.lean — T37 cycle 1744 (goal G852d): generalized pigeonhole, the form needed to iterate the
  extraction on nested grids: a list of m·N + 1 values below N takes some value at least m + 1 times.
  Σ_{v<N} #v(L) = |L| for entries < N, so if every count were ≤ m the sum would be ≤ m·N. The value is found
  by a bounded Boolean search. Lean 4 core, hand proofs, no axioms.
-/
import ns.Pigeon
import lib.Semi

namespace PigeonMany
open Pigeon

def cnt (v : Nat) : List Nat → Nat
  | [] => 0
  | y :: l => cond (Nat.beq v y) 1 0 + cnt v l

/-- Σ_{v < N} g v. -/
def sumB (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumB g N + g N

def allLt (N : Nat) : List Nat → Prop
  | [] => True
  | y :: l => y < N ∧ allLt N l

theorem lt_irr : ∀ m : Nat, ¬ m < m
  | 0, h => Nat.not_lt_zero 0 h
  | m + 1, h => lt_irr m (Nat.lt_of_succ_lt_succ h)

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_eq _ _ e) h

theorem delta_zero (y : Nat) : ∀ N, N ≤ y → sumB (fun v => cond (Nat.beq v y) 1 0) N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show sumB (fun v => cond (Nat.beq v y) 1 0) N + cond (Nat.beq N y) 1 0 = 0
    have hne : N ≠ y := fun e => by rw [e] at h; exact lt_irr y h
    rw [delta_zero y N (Nat.le_of_succ_le h), beq_ne hne]
    rfl

theorem delta_one (y : Nat) : ∀ N, y < N → sumB (fun v => cond (Nat.beq v y) 1 0) N = 1
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show sumB (fun v => cond (Nat.beq v y) 1 0) N + cond (Nat.beq N y) 1 0 = 1
    cases Nat.lt_or_ge y N with
    | inl hl =>
      have hne : N ≠ y := fun e => by rw [e] at hl; exact lt_irr y hl
      rw [delta_one y N hl, beq_ne hne]
      rfl
    | inr hg =>
      have e : y = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [delta_zero y N hg, e, beq_refl]
      rfl

theorem sumB_add (f g : Nat → Nat) : ∀ N, sumB (fun v => f v + g v) N = sumB f N + sumB g N
  | 0 => rfl
  | N + 1 => by
    show sumB (fun v => f v + g v) N + (f N + g N) = (sumB f N + f N) + (sumB g N + g N)
    rw [sumB_add f g N]
    lib_nat

theorem sum_cnt (N : Nat) : ∀ L : List Nat, allLt N L → sumB (fun v => cnt v L) N = L.length
  | [], _ => by
    show sumB (fun _ => 0) N = 0
    induction N with
    | zero => rfl
    | succ N ih => show sumB (fun _ => 0) N + 0 = 0; rw [ih True.intro]
  | y :: l, h => by
    show sumB (fun v => cond (Nat.beq v y) 1 0 + cnt v l) N = l.length + 1
    rw [sumB_add, delta_one y N h.1, sum_cnt N l h.2, Nat.add_comm]

theorem sum_le (g : Nat → Nat) (m : Nat) : ∀ N, (∀ v, v < N → g v ≤ m) → sumB g N ≤ m * N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => by
    show sumB g N + g N ≤ m * (N + 1)
    rw [Nat.mul_succ]
    exact Nat.add_le_add (sum_le g m N (fun v hv => h v (Nat.lt_succ_of_lt hv))) (h N (Nat.lt_succ_self N))

def searchM (L : List Nat) (m : Nat) : Nat → Bool
  | 0 => false
  | N + 1 => searchM L m N || Nat.blt m (cnt N L)

theorem searchM_true (L : List Nat) (m : Nat) : ∀ N, searchM L m N = true → ∃ v, v < N ∧ m + 1 ≤ cnt v L
  | 0, h => Bool.noConfusion h
  | N + 1, h => by
    cases or_cases h with
    | inl h1 =>
      cases searchM_true L m N h1 with
      | intro v hv => exact ⟨v, Nat.lt_succ_of_lt hv.1, hv.2⟩
    | inr h2 => exact ⟨N, Nat.lt_succ_self N, Nat.le_of_ble_eq_true h2⟩

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem searchM_false (L : List Nat) (m : Nat) : ∀ N, searchM L m N = false → ∀ v, v < N → cnt v L ≤ m
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | N + 1, h, v, hv => by
    have hN : Nat.blt m (cnt N L) = false := by
      cases e : Nat.blt m (cnt N L) with
      | false => rfl
      | true =>
        have : searchM L m (N + 1) = true := by
          show (searchM L m N || Nat.blt m (cnt N L)) = true; rw [e]; cases searchM L m N <;> rfl
        rw [h] at this; exact Bool.noConfusion this
    have hS : searchM L m N = false := by
      cases e : searchM L m N with
      | false => rfl
      | true =>
        have : searchM L m (N + 1) = true := by show (searchM L m N || Nat.blt m (cnt N L)) = true; rw [e]; rfl
        rw [h] at this; exact Bool.noConfusion this
    cases Nat.lt_or_ge v N with
    | inl hl => exact searchM_false L m N hS v hl
    | inr hg =>
      have e : v = N := Nat.le_antisymm (Nat.le_of_lt_succ hv) hg
      rw [e]
      cases Nat.lt_or_ge (cnt N L) (m + 1) with
      | inl hl => exact Nat.le_of_lt_succ hl
      | inr hg' =>
        have : Nat.blt m (cnt N L) = true := ble_of_le _ _ hg'
        rw [hN] at this; exact Bool.noConfusion this

/-- **Generalized pigeonhole.** -/
theorem pigeon_many (m N : Nat) (L : List Nat) (hl : m * N + 1 ≤ L.length) (hL : allLt N L) :
    ∃ v, v < N ∧ m + 1 ≤ cnt v L := by
  cases e : searchM L m N with
  | true => exact searchM_true L m N e
  | false =>
    have hs := sum_le (fun v => cnt v L) m N (searchM_false L m N e)
    rw [sum_cnt N L hL] at hs
    exact absurd (Nat.le_trans hl hs) (fun h => lt_irr _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h))

end PigeonMany

#print axioms PigeonMany.delta_one
#print axioms PigeonMany.sum_cnt
#print axioms PigeonMany.sum_le
#print axioms PigeonMany.searchM_false
#print axioms PigeonMany.pigeon_many
