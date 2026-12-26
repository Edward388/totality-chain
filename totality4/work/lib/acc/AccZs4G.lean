/-
  lib/acc/AccZs4G.lean — T46 shared library, P vs NP cell 5' (round 1356, zs4_hard quadratic ladder: global blocks).
  Segment i of length L is the set of inputs j with i L <= j < i L + L (inS). seg_sum: a sum over j < n restricted to
  segment i is the sum over its local indices k < L, once (i + 1) L <= n. seg_one: an input lies in at most one segment,
  so sum_i [inS i j] <= 1. pick_split: a set Y with a chosen member o splits as (Y without o) + [k = o].
    inS (definition); ble_t, ble_f, zsum, seg_sum, and_l, and_r, seg_uniq, one_le, seg_one, pick_split
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZs4C
namespace LibAccZs4G
set_option autoImplicit false
open LibMod (md)
open LibAccCoverB (sumN sum_add sum_le sum_const)
open LibAccTernPar (sum_congr sum_split)
open LibAccZs4Q (dlt beq_ne beq_self sum_dlt0 sum_dlt)

/-- input j lies in segment i of length L. -/
def inS (L i j : Nat) : Bool := Nat.ble (i * L) j && Nat.blt j (i * L + L)

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_f {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases e : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt h)

theorem zsum (f : Nat → Nat) : ∀ n, (∀ j, j < n → f j = 0) → sumN f n = 0
  | 0, _ => rfl
  | k + 1, h => by
    show sumN f k + f k = 0
    rw [zsum f k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- **A sum restricted to one segment.** -/
theorem seg_sum (L i n : Nat) (F : Nat → Nat) (hn : (i + 1) * L ≤ n) :
    sumN (fun j => cond (inS L i j) (F j) 0) n = sumN (fun k => F (i * L + k)) L := by
  obtain ⟨r, hr⟩ := Nat.le.dest hn
  have e0 : (i + 1) * L = i * L + L := by lib_nat
  rw [← hr, e0, sum_split, sum_split]
  have z1 : sumN (fun j => cond (inS L i j) (F j) 0) (i * L) = 0 := by
    refine zsum _ _ (fun j hj => ?_)
    show cond (Nat.ble (i * L) j && Nat.blt j (i * L + L)) (F j) 0 = 0
    rw [ble_f hj]; rfl
  have z3 : sumN (fun t => cond (inS L i (i * L + L + t)) (F (i * L + L + t)) 0) r = 0 := by
    refine zsum _ _ (fun t _ => ?_)
    show cond (Nat.ble (i * L) (i * L + L + t) && Nat.ble (i * L + L + t + 1) (i * L + L)) _ 0 = 0
    rw [ble_f (show i * L + L < i * L + L + t + 1 from Nat.lt_succ_of_le (Nat.le_add_right _ _))]
    cases Nat.ble (i * L) (i * L + L + t) <;> rfl
  rw [z1, z3, Nat.zero_add, Nat.add_zero]
  refine sum_congr _ _ L (fun k hk => ?_)
  show cond (Nat.ble (i * L) (i * L + k) && Nat.ble (i * L + k + 1) (i * L + L)) _ 0 = _
  rw [ble_t (Nat.le_add_right _ _), ble_t (show i * L + k + 1 ≤ i * L + L from Nat.add_le_add_left hk _)]
  rfl

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem seg_uniq (L i i' j : Nat) (h : inS L i j = true) (h' : inS L i' j = true) : i = i' := by
  have a1 : i * L ≤ j := Nat.le_of_ble_eq_true (and_l h)
  have a2 : j + 1 ≤ i * L + L := Nat.le_of_ble_eq_true (and_r h)
  have b1 : i' * L ≤ j := Nat.le_of_ble_eq_true (and_l h')
  have b2 : j + 1 ≤ i' * L + L := Nat.le_of_ble_eq_true (and_r h')
  match Nat.lt_or_ge i i' with
  | .inl l =>
    have : (i + 1) * L ≤ i' * L := Nat.mul_le_mul_right L l
    have e : (i + 1) * L = i * L + L := by lib_nat
    rw [e] at this
    exact absurd (Nat.le_trans (Nat.le_trans a2 this) b1) (Nat.not_succ_le_self j)
  | .inr g =>
    match Nat.lt_or_ge i' i with
    | .inl l =>
      have : (i' + 1) * L ≤ i * L := Nat.mul_le_mul_right L l
      have e : (i' + 1) * L = i' * L + L := by lib_nat
      rw [e] at this
      exact absurd (Nat.le_trans (Nat.le_trans b2 this) a1) (Nat.not_succ_le_self j)
    | .inr g' => exact Nat.le_antisymm g' g

/-- at most one index satisfies p: the count of p is at most one. -/
theorem one_le (p : Nat → Bool) (hp : ∀ i i', p i = true → p i' = true → i = i') :
    ∀ m, sumN (fun i => cond (p i) 1 0) m ≤ 1 ∧ (sumN (fun i => cond (p i) 1 0) m = 1 → ∃ i, i < m ∧ p i = true)
  | 0 => ⟨Nat.zero_le 1, fun h => absurd (show (0 : Nat) = 1 from h) (by decide)⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := one_le p hp k
    show sumN (fun i => cond (p i) 1 0) k + cond (p k) 1 0 ≤ 1 ∧
      (sumN (fun i => cond (p i) 1 0) k + cond (p k) 1 0 = 1 → ∃ i, i < k + 1 ∧ p i = true)
    cases e : p k
    · show _ + 0 ≤ 1 ∧ (_ + 0 = 1 → _)
      rw [Nat.add_zero]
      exact ⟨ih1, fun h => let ⟨i, hi, pi⟩ := ih2 h; ⟨i, Nat.lt_succ_of_lt hi, pi⟩⟩
    · show _ + 1 ≤ 1 ∧ (_ + 1 = 1 → _)
      refine ⟨?_, fun _ => ⟨k, Nat.lt_succ_self k, e⟩⟩
      cases e2 : sumN (fun i => cond (p i) 1 0) k with
      | zero => exact Nat.le_refl _
      | succ c =>
        exfalso
        have hs1 : sumN (fun i => cond (p i) 1 0) k = 1 := by
          rw [e2]; rw [e2] at ih1; exact Nat.le_antisymm ih1 (Nat.succ_le_succ (Nat.zero_le c))
        obtain ⟨i, hi, pi⟩ := ih2 hs1
        exact Nat.lt_irrefl k (hp i k pi e ▸ hi)

theorem seg_one (L j : Nat) (m : Nat) : sumN (fun i => cond (inS L i j) 1 0) m ≤ 1 :=
  (one_le (fun i => inS L i j) (fun i i' h h' => seg_uniq L i i' j h h') m).1

/-- a set with a chosen member splits into the rest and the member. -/
theorem pick_split (Y : Nat → Bool) (o : Nat) (ho : Y o = true) (k : Nat) :
    cond (Y k && !Nat.beq k o) 1 0 + dlt k o = cond (Y k) 1 0 := by
  match Nat.decEq k o with
  | isTrue q =>
    subst q
    show cond (Y k && !Nat.beq k k) 1 0 + cond (Nat.beq k k) 1 0 = cond (Y k) 1 0
    rw [beq_self, ho]; rfl
  | isFalse q =>
    show cond (Y k && !Nat.beq k o) 1 0 + cond (Nat.beq k o) 1 0 = cond (Y k) 1 0
    rw [beq_ne k o q]
    cases Y k <;> rfl

end LibAccZs4G

#print axioms LibAccZs4G.ble_t
#print axioms LibAccZs4G.ble_f
#print axioms LibAccZs4G.zsum
#print axioms LibAccZs4G.seg_sum
#print axioms LibAccZs4G.and_l
#print axioms LibAccZs4G.and_r
#print axioms LibAccZs4G.seg_uniq
#print axioms LibAccZs4G.one_le
#print axioms LibAccZs4G.seg_one
#print axioms LibAccZs4G.pick_split
