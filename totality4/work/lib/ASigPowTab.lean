/-
  lib/ASigPowTab.lean — T46 shared library (σ(p^a) equal to a power of another prime, small pairs):
    sig11_pow5     σ(11^c) = 5^k   ⇒  c = 0      (engine: 11 has order 25 mod 125, 11^25 ≡ 1 mod 3001)
    sig5_pow3      σ(5^b)  = 3^k   ⇒  b = 0      (engine test exp53)
    sig13_pow7     σ(13^c) = 7^k   ⇒  c = 0      (engine test exp137)
    sig3_pow11     σ(3^a)  = 11^k  ⇒  a = 0 ∨ a = 4   (AExp311.s_le2; σ(3^4) = 121)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigPowEq
import lib.AExp311

namespace LibASigPowTab
open DetChain LibInt LibAOddPerfectList LibAPowCycle LibASigPowEq

theorem p5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- (P + 1)^(a+1) = P + 1 forces a = 0 (any base > 1). -/
theorem exp_zero {P : Nat} (hP : 0 < P) (a : Nat) (h : (P + 1) * (P + 1) ^ a = P * 1 + 1) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    have hpos := LibMobiusPow.pw_pos (Nat.succ_pos P) a
    have e : (P + 1) * (P + 1) ^ (a + 1) = (P + 1) * ((P + 1) ^ a * P) + (P + 1) * (P + 1) ^ a := by
      show (P + 1) * ((P + 1) ^ a * (P + 1)) = _
      generalize (P + 1) ^ a = X; lib_nat
    rw [e] at h
    have h1 : (P + 1) * (P + 1) ^ a ≤ P * 1 + 1 := by rw [← h]; exact Nat.le_add_left _ _
    have h2 : P + 1 ≤ (P + 1) * (P + 1) ^ a := by
      have := Nat.mul_le_mul_left (P + 1) hpos; rwa [Nat.mul_one] at this
    have h3 : 0 < (P + 1) * ((P + 1) ^ a * P) := Nat.mul_pos (Nat.succ_pos P) (Nat.mul_pos hpos hP)
    have h4 : (P + 1) * ((P + 1) ^ a * P) + (P + 1) * (P + 1) ^ a > P * 1 + 1 := by
      rw [Nat.mul_one]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left h3) (Nat.add_le_add_left h2 _)
    exact absurd h (Nat.ne_of_gt h4)

set_option maxRecDepth 20000 in
/-- **σ(11^c) is a power of 5 only for c = 0.** -/
theorem sig11_pow5 (c k : Nat) (hS : LibDivFun.sig intR 1 (11 ^ c) = ((5 ^ k : Nat) : Int)) : c = 0 := by
  have hc := closed_nat (P := 10) p11 c _ hS
  cases k with
  | zero => exact exp_zero (by decide) c hc.symm
  | succ k => cases k with
    | zero =>
      have h0 : 11 * 4 + 7 = 11 * 11 ^ c + 0 := hc
      exact (LibAOddPerfect357.mod_ne 11 (r := 7) (s := 0) (by decide) (by decide) (by decide) 4 (11 ^ c) h0).elim
    | succ k =>
      exact (sig_engine (q := 5) (K := 2) (M := 125) (N := 3001) (U := 24) (V := 249) (W := 2) p11 (by decide)
        (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) c k hS).elim

/-- **σ(5^b) is a power of 3 only for b = 0.** -/
theorem sig5_pow3 (b k : Nat) (hS : LibDivFun.sig intR 1 (5 ^ b) = ((3 ^ k : Nat) : Int)) : b = 0 := by
  have hc := closed_nat (P := 4) p5 b _ hS
  cases k with
  | zero => exact exp_zero (by decide) b hc.symm
  | succ k => cases k with
    | zero =>
      have h0 : 5 * 2 + 3 = 5 * 5 ^ b + 0 := hc
      exact (LibAOddPerfect357.mod_ne 5 (r := 3) (s := 0) (by decide) (by decide) (by decide) 2 (5 ^ b) h0).elim
    | succ k =>
      exact LibAExpEngine.exp53 k (b + 1) (show 5 ^ b * 5 = _ by rw [Nat.mul_comm]; exact hc.symm) |>.elim

/-- **σ(13^c) is a power of 7 only for c = 0.** -/
theorem sig13_pow7 (c k : Nat) (hS : LibDivFun.sig intR 1 (13 ^ c) = ((7 ^ k : Nat) : Int)) : c = 0 := by
  have hc := closed_nat (P := 12) p13 c _ hS
  cases k with
  | zero => exact exp_zero (by decide) c hc.symm
  | succ k => cases k with
    | zero =>
      have h0 : 13 * 6 + 7 = 13 * 13 ^ c + 0 := hc
      exact (LibAOddPerfect357.mod_ne 13 (r := 7) (s := 0) (by decide) (by decide) (by decide) 6 (13 ^ c) h0).elim
    | succ k =>
      exact LibAExpEngine.exp137 k (c + 1) (show 13 ^ c * 13 = _ by rw [Nat.mul_comm]; exact hc.symm) |>.elim

/-- **σ(3^a) is a power of 11 only for a = 0 or a = 4.** -/
theorem sig3_pow11 (a k : Nat) (hS : LibDivFun.sig intR 1 (3 ^ a) = ((11 ^ k : Nat) : Int)) : a = 0 ∨ a = 4 := by
  have hc := closed_nat (P := 2) p3 a _ hS
  have hk := LibAExp311.s_le2 k (a + 1) (show 3 ^ a * 3 = _ by rw [Nat.mul_comm]; exact hc.symm)
  match k, hk with
  | 0, _ => exact Or.inl (exp_zero (by decide) a hc.symm)
  | 1, _ =>
    have h0 : 3 * 7 + 2 = 3 * 3 ^ a + 0 := hc
    exact (LibAOddPerfect357.mod_ne 3 (r := 2) (s := 0) (by decide) (by decide) (by decide) 7 (3 ^ a) h0).elim
  | 2, _ =>
    have h0 : 3 * 3 ^ a = 243 := hc.symm
    match a, h0 with
    | 0, h0 => exact absurd h0 (by decide)
    | 1, h0 => exact absurd h0 (by decide)
    | 2, h0 => exact absurd h0 (by decide)
    | 3, h0 => exact absurd h0 (by decide)
    | 4, _ => exact Or.inr rfl
    | a + 5, h0 =>
      have e : 3 * 3 ^ (a + 5) = 243 * (3 * 3 ^ a) := by
        show 3 * (3 ^ a * 3 * 3 * 3 * 3 * 3) = _; generalize 3 ^ a = X; lib_nat
      rw [e] at h0
      have hp := LibMobiusPow.pw_pos (by decide : 0 < 3) a
      have h1 : 243 * 3 ≤ 243 * (3 * 3 ^ a) := Nat.mul_le_mul_left 243 (by
        have := Nat.mul_le_mul_left 3 hp; rwa [Nat.mul_one] at this)
      rw [h0] at h1
      exact absurd h1 (by decide)
  | k + 3, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)

end LibASigPowTab

#print axioms LibASigPowTab.exp_zero
#print axioms LibASigPowTab.sig11_pow5
#print axioms LibASigPowTab.sig5_pow3
#print axioms LibASigPowTab.sig13_pow7
#print axioms LibASigPowTab.sig3_pow11

#print axioms LibASigPowTab.p5
#print axioms LibASigPowTab.p11
#print axioms LibASigPowTab.p13
