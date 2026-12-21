/-
  lib/acc/AccDepthLog.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, size bookkeeping for B3 of window 5):
  depth B (the least j with B < 2^j, a ceiling of log2) behaves like a logarithm, so the norm recursion of AccFold2 can
  be followed in log scale: depth (N · (5B)^(s · D)) ≤ depth N + s · D · depth (5B).
    mul_lt_mul', depth_mul      depth (a b) ≤ depth a + depth b
    pow_lt_two, depth_pow       depth (a^(k+1)) ≤ (k+1) · depth a
    depth_step                  the log form of one step of DNu2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFold2

namespace LibAccDepthLog
open LibAccAmpDepth LibAccFold2 LibAccSeedPrefix LibAccLayerNormP

theorem mul_lt_mul' {a b X Y : Nat} (ha : a < X) (hb : b < Y) : a * b < X * Y := by
  have hY : 1 ≤ Y := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have h1 : a * b ≤ a * Y := Nat.mul_le_mul_left a (Nat.le_of_lt hb)
  have h2 : a * Y < (a + 1) * Y := by
    have e : (a + 1) * Y = a * Y + Y := by lib_nat
    rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hY _)
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right Y ha))

/-- **depth is subadditive.** -/
theorem depth_mul (a b : Nat) : depth (a * b) ≤ depth a + depth b := by
  apply depth_min
  rw [pow_add']
  exact mul_lt_mul' (depth_spec a) (depth_spec b)

theorem pow_lt_two (a : Nat) : ∀ k, a ^ (k + 1) < 2 ^ ((k + 1) * depth a)
  | 0 => by
    show 1 * a < 2 ^ (1 * depth a)
    rw [Nat.one_mul, Nat.one_mul]; exact depth_spec a
  | k + 1 => by
    show a ^ (k + 1) * a < 2 ^ ((k + 1 + 1) * depth a)
    have e : (k + 1 + 1) * depth a = (k + 1) * depth a + depth a := by generalize depth a = d; lib_nat
    rw [e]
    have h := mul_lt_mul' (pow_lt_two a k) (depth_spec a)
    rw [← pow_add'] at h
    exact h

/-- **depth of a power.** -/
theorem depth_pow (a k : Nat) : depth (a ^ (k + 1)) ≤ (k + 1) * depth a := depth_min _ _ (pow_lt_two a k)

theorem depth_pow' (a m : Nat) (hm : 1 ≤ m) : depth (a ^ m) ≤ m * depth a :=
  match Nat.le.dest hm with
  | ⟨k, hk⟩ => by
    rw [← hk, Nat.add_comm 1 k]; exact depth_pow a k

/-- **one step of DNu2 in log scale:** depth (N (5B)^(s D)) ≤ depth N + s D depth (5B) (s D ≥ 1). -/
theorem depth_step (N B s D : Nat) (h : 1 ≤ s * D) :
    depth (N * (5 * B) ^ (s * D)) ≤ depth N + s * D * depth (5 * B) :=
  Nat.le_trans (depth_mul _ _) (Nat.add_le_add_left (depth_pow' _ _ h) _)

end LibAccDepthLog

#print axioms LibAccDepthLog.mul_lt_mul'
#print axioms LibAccDepthLog.depth_mul
#print axioms LibAccDepthLog.pow_lt_two
#print axioms LibAccDepthLog.depth_pow
#print axioms LibAccDepthLog.depth_pow'
#print axioms LibAccDepthLog.depth_step
