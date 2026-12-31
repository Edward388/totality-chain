/-
  lib/DivModOwn.lean — T46 shared library, cycle 478 (G128b1): own division with remainder (without Nat./, %).

  m = m' + 1 > 0:
    dm m p          (quotient, remainder): dm 0 = (0, 0); when the remainder reaches m − 1, quotient + 1
    dm_inv          (dm p).1 · m + (dm p).2 = p,  (dm p).2 < m
    dm_spec         j < m ⇒ dm (i·m + j) = (i, j)
    dm_lt           p < n·m ⇒ (dm p).1 < n
  (Flattening of pair indices (i, j) ↦ i·m + j and its inverse — the permutation for G128b3.)
  Lean 4 core only, no axioms.
-/
import lib.ClebschGordan

namespace LibDivModOwn

def dm (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | p + 1 => cond (Nat.beq ((dm m p).2 + 1) m) ((dm m p).1 + 1, 0) ((dm m p).1, (dm m p).2 + 1)

theorem beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact LibMod.beq_self b

theorem dm_inv (m' : Nat) : ∀ p, (dm (m' + 1) p).1 * (m' + 1) + (dm (m' + 1) p).2 = p ∧ (dm (m' + 1) p).2 < m' + 1
  | 0 => ⟨by show 0 * (m' + 1) + 0 = 0; rw [Nat.zero_mul], Nat.zero_lt_succ m'⟩
  | p + 1 => by
    have ⟨h1, h2⟩ := dm_inv m' p
    generalize hq : (dm (m' + 1) p).1 = q at h1 h2
    generalize hr : (dm (m' + 1) p).2 = r at h1 h2
    show (cond (Nat.beq ((dm (m' + 1) p).2 + 1) (m' + 1)) ((dm (m' + 1) p).1 + 1, 0) ((dm (m' + 1) p).1, (dm (m' + 1) p).2 + 1)).1 * (m' + 1)
        + (cond (Nat.beq ((dm (m' + 1) p).2 + 1) (m' + 1)) ((dm (m' + 1) p).1 + 1, 0) ((dm (m' + 1) p).1, (dm (m' + 1) p).2 + 1)).2 = p + 1
      ∧ (cond (Nat.beq ((dm (m' + 1) p).2 + 1) (m' + 1)) ((dm (m' + 1) p).1 + 1, 0) ((dm (m' + 1) p).1, (dm (m' + 1) p).2 + 1)).2 < m' + 1
    rw [hq, hr]
    cases Nat.decEq (r + 1) (m' + 1) with
    | isTrue e =>
      rw [beq_true e]
      refine ⟨?_, Nat.zero_lt_succ m'⟩
      show (q + 1) * (m' + 1) + 0 = p + 1
      rw [← h1, ← e]; rw [Nat.succ_mul]; lib_nat
    | isFalse e =>
      rw [LibDetAlt.beq_ne e]
      exact ⟨by show q * (m' + 1) + (r + 1) = p + 1; rw [← h1]; lib_nat,
        Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h2) e⟩

theorem dm_spec (m' : Nat) (i : Nat) : ∀ j, j < m' + 1 → dm (m' + 1) (i * (m' + 1) + j) = (i, j) := by
  induction i with
  | zero =>
    intro j
    induction j with
    | zero => intro _; show dm (m' + 1) (0 * (m' + 1) + 0) = (0, 0); rw [Nat.zero_mul]; rfl
    | succ j ih =>
      intro hj
      have e := ih (Nat.lt_of_succ_lt hj)
      show cond (Nat.beq ((dm (m' + 1) (0 * (m' + 1) + j)).2 + 1) (m' + 1))
        ((dm (m' + 1) (0 * (m' + 1) + j)).1 + 1, 0)
        ((dm (m' + 1) (0 * (m' + 1) + j)).1, (dm (m' + 1) (0 * (m' + 1) + j)).2 + 1) = _
      rw [e]
      show cond (Nat.beq (j + 1) (m' + 1)) (0 + 1, 0) (0, j + 1) = (0, j + 1)
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt hj)]; rfl
  | succ i ih =>
    have top : dm (m' + 1) ((i + 1) * (m' + 1) + 0) = (i + 1, 0) := by
      have e := ih m' (Nat.lt_succ_self m')
      rw [show (i + 1) * (m' + 1) + 0 = i * (m' + 1) + m' + 1 by rw [Nat.succ_mul]; lib_nat]
      show cond (Nat.beq ((dm (m' + 1) (i * (m' + 1) + m')).2 + 1) (m' + 1))
        ((dm (m' + 1) (i * (m' + 1) + m')).1 + 1, 0)
        ((dm (m' + 1) (i * (m' + 1) + m')).1, (dm (m' + 1) (i * (m' + 1) + m')).2 + 1) = _
      rw [e]
      show cond (Nat.beq (m' + 1) (m' + 1)) (i + 1, 0) (i, m' + 1) = (i + 1, 0)
      rw [LibMod.beq_self]; rfl
    intro j
    induction j with
    | zero => intro _; exact top
    | succ j ihj =>
      intro hj
      have e := ihj (Nat.lt_of_succ_lt hj)
      show cond (Nat.beq ((dm (m' + 1) ((i + 1) * (m' + 1) + j)).2 + 1) (m' + 1))
        ((dm (m' + 1) ((i + 1) * (m' + 1) + j)).1 + 1, 0)
        ((dm (m' + 1) ((i + 1) * (m' + 1) + j)).1, (dm (m' + 1) ((i + 1) * (m' + 1) + j)).2 + 1) = _
      rw [e]
      show cond (Nat.beq (j + 1) (m' + 1)) (i + 1 + 1, 0) (i + 1, j + 1) = (i + 1, j + 1)
      rw [LibDetAlt.beq_ne (Nat.ne_of_lt hj)]; rfl

theorem dm_lt (m' n p : Nat) (hp : p < n * (m' + 1)) : (dm (m' + 1) p).1 < n := by
  have ⟨h1, _⟩ := dm_inv m' p
  cases Nat.decLt (dm (m' + 1) p).1 n with
  | isTrue h => exact h
  | isFalse h =>
    have hge : n * (m' + 1) ≤ (dm (m' + 1) p).1 * (m' + 1) := Nat.mul_le_mul_right _ (Nat.le_of_not_lt h)
    have : n * (m' + 1) ≤ p := by rw [← h1]; exact Nat.le_trans hge (Nat.le_add_right _ _)
    exact absurd hp (Nat.not_lt_of_le this)

end LibDivModOwn

#print axioms LibDivModOwn.dm_inv
#print axioms LibDivModOwn.dm_spec
#print axioms LibDivModOwn.dm_lt

#print axioms LibDivModOwn.beq_true
