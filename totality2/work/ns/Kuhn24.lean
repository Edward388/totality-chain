/-
  ns/Kuhn24.lean — T37 goal NS-CN1c-4 (the labelling of approximate zeros is a Sperner labelling): for a sign test
  neg v i (meaning D_i(v) < 0 for the displacement D = F − v of a self map F of the box {0, …, M}ⁿ) the label
    lab v = the first i < n with  neg v i  or  v_i = M,   and n when there is none
  is a Sperner labelling (ns/Kuhn18.Sperner) as soon as neg v q is false on the bottom faces v_q = 0. A vertex with
  label i < n has D_i < 0 or v_i = M; a vertex with label n has neg v i false for every i < n.
    scan, scan_ge, scan_le, scan_hit, scan_true, scan_false     first true index of a Boolean test, by hand
    labT, lab, lab_sperner, lab_lt, lab_n
  Lean 4 core plus ns/Kuhn18. Proofs by hand.
-/
import ns.Kuhn18

namespace Kuhn24
open Kuhn3 Kuhn18

/-- The first index j ∈ [i, i + r) with t j, and i + r when there is none. -/
def scan (t : Nat → Bool) : Nat → Nat → Nat
  | i, 0 => i
  | i, r + 1 => cond (t i) i (scan t (i + 1) r)

theorem one_add' (k m : Nat) : k + 1 + m = k + (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

theorem scan_ge (t : Nat → Bool) : ∀ (r i : Nat), i ≤ scan t i r
  | 0, i => Nat.le_refl i
  | r + 1, i => by
    show i ≤ cond (t i) i (scan t (i + 1) r)
    cases h : t i with
    | true => exact Nat.le_refl i
    | false => exact Nat.le_trans (Nat.le_succ i) (scan_ge t r (i + 1))

theorem scan_le (t : Nat → Bool) : ∀ (r i : Nat), scan t i r ≤ i + r
  | 0, i => Nat.le_refl i
  | r + 1, i => by
    show cond (t i) i (scan t (i + 1) r) ≤ i + (r + 1)
    cases h : t i with
    | true => exact Nat.le_add_right i (r + 1)
    | false =>
      have e := one_add' i r
      rw [← e]
      exact scan_le t r (i + 1)

/-- **A true index bounds the scan.** -/
theorem scan_hit (t : Nat → Bool) (p : Nat) (hp : t p = true) : ∀ (r i d : Nat), i + d = p → scan t i r ≤ p
  | 0, i, d, h => by
    show i ≤ p
    rw [← h]
    exact Nat.le_add_right i d
  | r + 1, i, d, h => by
    show cond (t i) i (scan t (i + 1) r) ≤ p
    cases hi : t i with
    | true =>
      show i ≤ p
      rw [← h]
      exact Nat.le_add_right i d
    | false =>
      cases d with
      | zero =>
        have e : i = p := h
        rw [e, hp] at hi
        exact Bool.noConfusion hi
      | succ d =>
        exact scan_hit t p hp r (i + 1) d (Eq.trans (one_add' i d) h)

/-- **Below the end, the scan stops at a true index.** -/
theorem scan_true (t : Nat → Bool) : ∀ (r i : Nat), scan t i r < i + r → t (scan t i r) = true
  | 0, i, h => absurd h (Nat.lt_irrefl i)
  | r + 1, i, h => by
    have h' : cond (t i) i (scan t (i + 1) r) < i + (r + 1) := h
    show t (cond (t i) i (scan t (i + 1) r)) = true
    cases hi : t i with
    | true => exact hi
    | false =>
      rw [hi] at h'
      have e := one_add' i r
      rw [← e] at h'
      exact scan_true t r (i + 1) h'

/-- **Before the scan, the test is false.** -/
theorem scan_false (t : Nat → Bool) : ∀ (r i d : Nat), i + d < scan t i r → t (i + d) = false
  | 0, i, d, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_right i d) h) (Nat.lt_irrefl i)
  | r + 1, i, d, h => by
    have h' : i + d < cond (t i) i (scan t (i + 1) r) := h
    cases hi : t i with
    | true =>
      rw [hi] at h'
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right i d) h') (Nat.lt_irrefl i)
    | false =>
      rw [hi] at h'
      cases d with
      | zero => exact hi
      | succ d =>
        have e := one_add' i d
        rw [← e] at h'
        rw [← e]
        exact scan_false t r (i + 1) d h'

/-- The test at index i: D_i(v) < 0 or v_i = M. -/
def labT (M : Nat) (neg : List Nat → Nat → Bool) (v : List Nat) (i : Nat) : Bool := neg v i || Nat.beq (atN v i) M

/-- The label of a grid point. -/
def lab (M n : Nat) (neg : List Nat → Nat → Bool) (v : List Nat) : Nat := scan (labT M neg v) 0 n

theorem or_true' : ∀ b : Bool, (b || true) = true
  | true => rfl
  | false => rfl

theorem or_left_f : ∀ (a b : Bool), (a || b) = false → a = false
  | false, _, _ => rfl
  | true, _, h => Bool.noConfusion h

/-- **The label is a Sperner labelling** when neg is false on the bottom faces. -/
theorem lab_sperner (M n : Nat) (hM : 0 < M) (neg : List Nat → Nat → Bool)
    (hbot : ∀ v q, atN v q = 0 → neg v q = false) : Sperner M n (lab M n neg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v _
    have h := scan_le (labT M neg v) n 0
    rw [zero_add'] at h
    exact h
  · intro v q _ hq h0 he
    have hlt : scan (labT M neg v) 0 n < 0 + n := by
      rw [zero_add']
      have e : scan (labT M neg v) 0 n = q := he
      rw [e]
      exact hq
    have ht := scan_true (labT M neg v) n 0 hlt
    have e : scan (labT M neg v) 0 n = q := he
    rw [e] at ht
    have hf : labT M neg v q = false := by
      show (neg v q || Nat.beq (atN v q) M) = false
      rw [hbot v q h0, h0]
      cases M with
      | zero => exact absurd hM (Nat.lt_irrefl 0)
      | succ M => rfl
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro v p _ _ hMp
    have ht : labT M neg v p = true := by
      show (neg v p || Nat.beq (atN v p) M) = true
      rw [hMp, beq_self]
      exact or_true' _
    exact scan_hit (labT M neg v) p ht n 0 p (zero_add' p)

/-- **A vertex with label i < n**: D_i < 0 or v_i = M. -/
theorem lab_lt (M n : Nat) (neg : List Nat → Nat → Bool) (v : List Nat) (i : Nat) (he : lab M n neg v = i)
    (hi : i < n) : neg v i = true ∨ atN v i = M := by
  have hlt : scan (labT M neg v) 0 n < 0 + n := by
    rw [zero_add']
    have e : scan (labT M neg v) 0 n = i := he
    rw [e]
    exact hi
  have ht := scan_true (labT M neg v) n 0 hlt
  have e : scan (labT M neg v) 0 n = i := he
  rw [e] at ht
  have ht' : (neg v i || Nat.beq (atN v i) M) = true := ht
  cases hn : neg v i with
  | true => exact Or.inl rfl
  | false =>
    rw [hn] at ht'
    have ht2 : Nat.beq (atN v i) M = true := ht'
    exact Or.inr (eq_of_beq _ _ ht2)

/-- **A vertex with label n**: neg v i is false for every i < n. -/
theorem lab_n (M n : Nat) (neg : List Nat → Nat → Bool) (v : List Nat) (he : lab M n neg v = n) :
    ∀ i, i < n → neg v i = false := by
  intro i hi
  have hlt : 0 + i < scan (labT M neg v) 0 n := by
    rw [zero_add']
    have e : scan (labT M neg v) 0 n = n := he
    rw [e]
    exact hi
  have hf := scan_false (labT M neg v) n 0 i hlt
  rw [zero_add'] at hf
  have hf2 : (neg v i || Nat.beq (atN v i) M) = false := hf
  exact or_left_f _ _ hf2

end Kuhn24

#print axioms Kuhn24.scan
#print axioms Kuhn24.one_add'
#print axioms Kuhn24.zero_add'
#print axioms Kuhn24.scan_ge
#print axioms Kuhn24.scan_le
#print axioms Kuhn24.scan_hit
#print axioms Kuhn24.scan_true
#print axioms Kuhn24.scan_false
#print axioms Kuhn24.labT
#print axioms Kuhn24.lab
#print axioms Kuhn24.or_true'
#print axioms Kuhn24.or_left_f
#print axioms Kuhn24.lab_sperner
#print axioms Kuhn24.lab_lt
#print axioms Kuhn24.lab_n
