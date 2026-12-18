/-
  lib/SU2WalkReflect.lean — T46 shared library: the first reflection principle for walks on the path graph
  {0, ..., k} against the untruncated multiplicities Bf of lib/SatoTateExp (reflection about k + 1).
    walk_reflect    m ≤ 2k + 2, n + l = k  ->  W_k(m, n) + Bf(m, k + 2 + l) = Bf(m, n)
    walk_reflect0   m ≤ 2k + 2  ->  W_k(m, 0) + Bf(m, 2k + 2) = Bf(m, 0)
    walk_top        W_k(2k + 2, 0) + 1 = Bf(2k + 2, 0)      (only the straight walk to k + 1 and back is lost)
    walk_reflect_k  m ≤ 2k + 2  ->  W_k(m, k) + Bf(m, k + 2) = Bf(m, k)
    level1_even     W_1(2m, 0) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2WalkBridge

namespace LibSU2WalkReflect
open DetChain LibRing LibSU2Walks LibSU2WalkProps LibSatoTateExp

theorem Bf_far (m p : Nat) (h : m < p) : Bf m p = 0 := by
  match Nat.le.dest h with
  | ⟨j, hj⟩ => rw [← hj, show m + 1 + j = m + 1 + j from rfl]; exact Bf_vanish m j

/-- **First reflection: m ≤ 2k + 2, n + l = k implies W_k(m, n) + Bf(m, k + 2 + l) = Bf(m, n).** -/
theorem walk_reflect (k : Nat) : ∀ m, m ≤ k + k + 2 → ∀ n l, n + l = k → W k m n + Bf m (k + 2 + l) = Bf m n
  | 0, _, n, l, _ => by
    rw [show k + 2 + l = (k + 1 + l) + 1 by lib_nat, Bf_zero_succ]
    cases n <;> rfl
  | m + 1, hm, 0, l, hl => by
    have hm' : m ≤ k + k + 1 := Nat.le_of_succ_le_succ hm
    have e : l = k := by rw [← hl]; lib_nat
    subst e
    rw [show l + 2 + l = (l + 1 + l) + 1 by lib_nat, Bf_succ_succ, W_succ0, Bf_succ_zero,
      Bf_far m (l + 1 + l + 2) (Nat.lt_of_le_of_lt hm' (by rw [show l + 1 + l + 2 = (l + l + 1) + 1 + 1 by lib_nat]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)))]
    match l with
    | 0 =>
      rw [W_top 0 m 1 (Nat.lt_succ_self 0)]
      show 0 + (0 + Bf m 1) = Bf m 1
      rw [Nat.zero_add, Nat.zero_add]
    | l' + 1 =>
      have ih := walk_reflect (l' + 1) m (Nat.le_trans hm' (Nat.le_succ _)) 1 l' (by lib_nat)
      rw [show l' + 1 + 1 + (l' + 1) = l' + 1 + 2 + l' by lib_nat, ← ih]
      lib_nat
  | m + 1, hm, n + 1, l, hl => by
    have hm' : m ≤ k + k + 2 := Nat.le_trans (Nat.le_of_succ_le_succ hm) (Nat.le_succ _)
    have hk : n + 1 ≤ k := by rw [← hl]; exact Nat.le_add_right _ _
    rw [W_succ k m n hk, show k + 2 + l = (k + 1 + l) + 1 by lib_nat, Bf_succ_succ, Bf_succ_succ,
      show k + 1 + l + 2 = k + 2 + (l + 1) by lib_nat]
    have h1 := walk_reflect k m hm' n (l + 1) (by rw [← hl] <;> lib_nat)
    have h2 : W k m (n + 2) + Bf m (k + 1 + l) = Bf m (n + 2) := by
      match l, hl with
      | 0, hl =>
        have e : n + 2 = k + 1 := by rw [← hl] <;> lib_nat
        rw [e, W_top k m (k + 1) (Nat.lt_succ_self k)]
        show 0 + Bf m (k + 1) = Bf m (k + 1)
        rw [Nat.zero_add]
      | l' + 1, hl =>
        rw [show k + 1 + (l' + 1) = k + 2 + l' by lib_nat]
        exact walk_reflect k m hm' (n + 2) l' (by rw [← hl] <;> lib_nat)
    rw [← h1, ← h2]
    generalize W k m n = a; generalize W k m (n + 2) = b; generalize Bf m (k + 2 + (l + 1)) = c; generalize Bf m (k + 1 + l) = d
    lib_nat

/-- **W_k(m, 0) + Bf(m, 2k + 2) = Bf(m, 0) for m ≤ 2k + 2.** -/
theorem walk_reflect0 (k m : Nat) (hm : m ≤ k + k + 2) : W k m 0 + Bf m (k + k + 2) = Bf m 0 := by
  rw [show k + k + 2 = k + 2 + k by lib_nat]; exact walk_reflect k m hm 0 k (by lib_nat)

/-- **W_k(2k + 2, 0) + 1 = Bf(2k + 2, 0).** -/
theorem walk_top (k : Nat) : W k (k + k + 2) 0 + 1 = Bf (k + k + 2) 0 := by
  have h := walk_reflect0 k (k + k + 2) (Nat.le_refl _)
  rw [Bf_diag2] at h; exact h

/-- **W_k(m, k) + Bf(m, k + 2) = Bf(m, k) for m ≤ 2k + 2.** -/
theorem walk_reflect_k (k m : Nat) (hm : m ≤ k + k + 2) : W k m k + Bf m (k + 2) = Bf m k :=
  walk_reflect k m hm k 0 rfl

/-- **Level 1: W_1(2m, 0) = 1.** -/
theorem level1_even : ∀ m, W 1 (m + m) 0 = 1
  | 0 => rfl
  | m + 1 => by
    rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by lib_nat, W_succ0, show (1 : Nat) = 0 + 1 from rfl,
      W_succ 1 (m + m) 0 (Nat.le_refl 1), W_top 1 (m + m) (0 + 2) (Nat.lt_succ_self 1), level1_even m]

end LibSU2WalkReflect

#print axioms LibSU2WalkReflect.Bf_far
#print axioms LibSU2WalkReflect.walk_reflect
#print axioms LibSU2WalkReflect.walk_reflect0
#print axioms LibSU2WalkReflect.walk_top
#print axioms LibSU2WalkReflect.walk_reflect_k
#print axioms LibSU2WalkReflect.level1_even
