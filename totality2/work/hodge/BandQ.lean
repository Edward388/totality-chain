/-
  hodge/BandQ.lean — HODGE goal HC-T3d-13 (the counts of the comparison in Q): with p = 1/k, k > 0,
      p^d C(k, d) <= 1                                     (the inner cells weigh at most 1)
      p^(e+1) nb <= (e + 1) (e + 2)^e p                    (the band weighs O(1/k))
  where C(k, e+1) + nb = C(k + e + 1, e + 1) (hodge/CellCount.total_cnt). From hodge/BandCnt.band_le and
  k + e + 1 <= k (e + 2).
    le_kd, mul_pow, add_le_cancel, nb_le     the counts in Nat
    kinv, inv_nn, inner_q, band_q            the statements in Q
  Lean 4 core plus hodge/BandCnt, hodge/RsumScale. Proofs by hand.
-/
import hodge.BandCnt
import hodge.RsumScale

namespace BandQ
open LibRat Open.RQ LibRing NSChain RatModel CornerCnt BandCnt RsumScale

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem le_kd (j e : Nat) : (j + 1) + (e + 1) ≤ (j + 1) * (e + 2) := by
  have r : (j + 1) * (e + 2) = j * (e + 1) + ((e + 1) + (j + 1)) := by
    rw [Nat.mul_succ, Nat.succ_mul, Nat.add_assoc]
  rw [r, Nat.add_comm (j + 1) (e + 1)]
  exact Nat.le_add_left _ _

theorem mul_assoc' (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.left_distrib, mul_assoc' a b c]

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', Nat.mul_comm a b, mul_assoc']

theorem mul_pow (a b : Nat) : ∀ d, (a * b) ^ d = a ^ d * b ^ d
  | 0 => rfl
  | d + 1 => by
    show (a * b) ^ d * (a * b) = (a ^ d * a) * (b ^ d * b)
    rw [mul_pow a b d, mul_assoc', mul_left_comm' (b ^ d) a b, ← mul_assoc']

theorem add_le_cancel : ∀ (a : Nat) {x y : Nat}, a + x ≤ a + y → x ≤ y
  | 0, x, y, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, x, y, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_le_cancel a (Nat.le_of_succ_le_succ h)

/-- **The band count is at most (e + 1) k^e (e + 2)^e.** -/
theorem nb_le (e k nb : Nat) (hk : 0 < k) (h : bin (e + 1) k + nb = bin (e + 1) (k + (e + 1))) :
    nb ≤ (e + 1) * (k ^ e * (e + 2) ^ e) := by
  have b := band_le e k
  rw [← h] at b
  have s := add_le_cancel _ b
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ j =>
    have t : (j + 1 + (e + 1)) ^ e ≤ (j + 1) ^ e * (e + 2) ^ e := by
      rw [← mul_pow]
      exact pow_mono e (le_kd j e)
    exact Nat.le_trans s (Nat.mul_le_mul (Nat.le_refl _) t)

theorem kinv (k : Nat) (hk : 0 < k) : M (qN k) (invQ (qN k)) = ratR.one := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ j =>
    apply mul_invQ
    rw [qN_cast]
    exact CNParam.cast_ne j

theorem inv_nn (k : Nat) (hk : 0 < k) : ratPos.nn (invQ (qN k)) := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ j => rw [qN_cast]; exact CNParam.iv_nn j

theorem kinv' (k : Nat) (hk : 0 < k) : M (invQ (qN k)) (qN k) = ratR.one := by
  rw [← kinv k hk]
  lib_ring

/-- **(1/k)^d C(k, d) <= 1.** -/
theorem inner_q (d k : Nat) (hk : 0 < k) :
    Le ratR ratCone (M (powQ (invQ (qN k)) d) (castN ratR (bin d k))) ratR.one := by
  have h := DyadicLarge.le_mul_nn ratR ratCone (powQ (invQ (qN k)) d) _ _ (pow_nn _ (inv_nn k hk) d)
    (cast_mono ratR ratCone _ _ (bin_le_pow d k))
  have e : M (powQ (invQ (qN k)) d) (castN ratR (k ^ d)) = ratR.one := by
    rw [cast_pow, ← qN_cast, ← pow_mul, kinv' k hk, pow_one]
  rw [e] at h
  exact h

/-- **(1/k)^(e+1) nb <= (e + 1) (e + 2)^e (1/k).** -/
theorem band_q (e k nb : Nat) (hk : 0 < k) (h : bin (e + 1) k + nb = bin (e + 1) (k + (e + 1))) :
    Le ratR ratCone (M (powQ (invQ (qN k)) (e + 1)) (castN ratR nb))
      (M (castN ratR ((e + 1) * (e + 2) ^ e)) (invQ (qN k))) := by
  have hl := DyadicLarge.le_mul_nn ratR ratCone (powQ (invQ (qN k)) (e + 1)) _ _ (pow_nn _ (inv_nn k hk) (e + 1))
    (cast_mono ratR ratCone _ _ (nb_le e k nb hk h))
  have u : M (powQ (qN k) e) (powQ (invQ (qN k)) e) = ratR.one := by
    rw [← pow_mul, kinv k hk, pow_one]
  have e1 : M (powQ (invQ (qN k)) (e + 1)) (castN ratR ((e + 1) * (k ^ e * (e + 2) ^ e)))
      = M (castN ratR ((e + 1) * (e + 2) ^ e)) (invQ (qN k)) := by
    rw [castN_mul, castN_mul, castN_mul, cast_pow k, ← qN_cast k]
    show M (M (powQ (invQ (qN k)) e) (invQ (qN k)))
        (M (castN ratR (e + 1)) (M (powQ (qN k) e) (castN ratR ((e + 2) ^ e))))
      = M (M (castN ratR (e + 1)) (castN ratR ((e + 2) ^ e))) (invQ (qN k))
    generalize castN ratR (e + 1) = c1
    generalize castN ratR ((e + 2) ^ e) = c2
    generalize invQ (qN k) = i at u ⊢
    generalize powQ i e = b at u ⊢
    generalize powQ (qN k) e = a at u ⊢
    calc M (M b i) (M c1 (M a c2)) = M (M (M a b) (M c1 c2)) i := by lib_ring
      _ = M (M c1 c2) i := by rw [u]; lib_ring
  rw [e1] at hl
  exact hl

end BandQ

#print axioms BandQ.le_kd
#print axioms BandQ.mul_assoc'
#print axioms BandQ.mul_left_comm'
#print axioms BandQ.mul_pow
#print axioms BandQ.add_le_cancel
#print axioms BandQ.nb_le
#print axioms BandQ.kinv
#print axioms BandQ.inv_nn
#print axioms BandQ.kinv'
#print axioms BandQ.inner_q
#print axioms BandQ.band_q
