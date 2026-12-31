/-
  lib/AOddPerfect357.lean — T46 shared library (no perfect number of the form 3^a 5^b 7^c):
    add_cancel_r     a + m = b + m  ⇒  a = b
    mod_ne           r, s < m, r ≠ s  ⇒  m x + r ≠ m y + s
    pow3_even        3^(2j) = 9^j
    pow9_mod5        3 · 9^j ≡ 3 or 2 (mod 5)
    pow9_mod7        3 · 9^j ≡ 3, 6 or 5 (mod 7)
    odd_pow'         (2R+1)^k is odd
    not_perfect_357  σ(3^a 5^b 7^c) ≠ 2 · 3^a 5^b 7^c
      (a odd: 4 | σ(3^a) but 2N ≡ 2 mod 4; a = 2j, j ≥ 1: 2σ(3^a) + 1 = 3 · 9^j, so σ(3^a) is prime to 2, 3, 5, 7,
       divides 2N, hence σ(3^a) = 1 — impossible; a = 0: two prime factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect4
import lib.AOddPerfectList

namespace LibAOddPerfect357
open DetChain LibInt LibAOddPerfect3 LibAOddPerfect4

theorem add_cancel_r : ∀ m a b : Nat, a + m = b + m → a = b
  | 0, _, _, h => h
  | m + 1, a, b, h => add_cancel_r m a b (Nat.succ.inj h)

theorem mod_ne (m : Nat) {r s : Nat} (hr : r < m) (hs : s < m) (hrs : r ≠ s) : ∀ x y, m * x + r ≠ m * y + s
  | 0, 0, h => hrs (by rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add] at h; exact h)
  | 0, y + 1, h => by
    rw [Nat.mul_zero, Nat.zero_add, show m * (y + 1) + s = m + (m * y + s) by lib_nat] at h
    exact Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (Nat.le.intro h.symm))
  | x + 1, 0, h => by
    rw [Nat.mul_zero, Nat.zero_add, show m * (x + 1) + r = m + (m * x + r) by lib_nat] at h
    exact Nat.lt_irrefl s (Nat.lt_of_lt_of_le hs (Nat.le.intro h))
  | x + 1, y + 1, h => by
    rw [show m * (x + 1) + r = (m * x + r) + m by lib_nat, show m * (y + 1) + s = (m * y + s) + m by lib_nat] at h
    exact mod_ne m hr hs hrs x y (add_cancel_r m _ _ h)

theorem pow3_even : ∀ j, 3 ^ (2 * j) = 9 ^ j
  | 0 => rfl
  | j + 1 => by
    show 3 ^ (2 * j) * 3 * 3 = 9 ^ j * 9
    rw [pow3_even j]; generalize 9 ^ j = X; lib_nat

theorem pow9_mod5 : ∀ j, ∃ t, 3 * 9 ^ j = 5 * t + 3 ∨ 3 * 9 ^ j = 5 * t + 2
  | 0 => ⟨0, Or.inl rfl⟩
  | j + 1 => by
    obtain ⟨t, ht⟩ := pow9_mod5 j
    have e : 3 * 9 ^ (j + 1) = 9 * (3 * 9 ^ j) := by
      show 3 * (9 ^ j * 9) = _; generalize 9 ^ j = X; lib_nat
    rw [e]
    cases ht with
    | inl h => exact ⟨9 * t + 5, Or.inr (by rw [h]; lib_nat)⟩
    | inr h => exact ⟨9 * t + 3, Or.inl (by rw [h]; lib_nat)⟩

theorem pow9_mod7 : ∀ j, ∃ t, 3 * 9 ^ j = 7 * t + 3 ∨ 3 * 9 ^ j = 7 * t + 6 ∨ 3 * 9 ^ j = 7 * t + 5
  | 0 => ⟨0, Or.inl rfl⟩
  | j + 1 => by
    obtain ⟨t, ht⟩ := pow9_mod7 j
    have e : 3 * 9 ^ (j + 1) = 9 * (3 * 9 ^ j) := by
      show 3 * (9 ^ j * 9) = _; generalize 9 ^ j = X; lib_nat
    rw [e]
    cases ht with
    | inl h => exact ⟨9 * t + 3, Or.inr (Or.inl (by rw [h]; lib_nat))⟩
    | inr h => cases h with
      | inl h => exact ⟨9 * t + 7, Or.inr (Or.inr (by rw [h]; lib_nat))⟩
      | inr h => exact ⟨9 * t + 6, Or.inl (by rw [h]; lib_nat)⟩

theorem odd_pow' (R : Nat) : ∀ k, ∃ S : Nat, (2 * R + 1) ^ k = 2 * S + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    obtain ⟨S, hS⟩ := odd_pow' R k
    exact ⟨2 * S * R + S + R, by show (2 * R + 1) ^ k * (2 * R + 1) = _; rw [hS]; lib_nat⟩

theorem odd_mul' {x y : Nat} (hx : ∃ S, x = 2 * S + 1) (hy : ∃ S, y = 2 * S + 1) : ∃ S, x * y = 2 * S + 1 := by
  obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy
  exact ⟨2 * s * t + s + t, by rw [hs, ht]; lib_nat⟩

theorem not_dvd_of_mod (m : Nat) {x r : Nat} (hm : 0 < m) (hr0 : 0 < r) (hr : r < m) (h : ∃ t, x = m * t + r) : ¬ m ∣ x :=
  fun ⟨k, hk⟩ => by
    obtain ⟨t, ht⟩ := h
    rw [ht] at hk
    exact mod_ne m hr hm (fun e => Nat.lt_irrefl 0 (e ▸ hr0)) t k (hk.trans (Nat.add_zero _).symm)

theorem p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p5 : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem cop_of_not_dvd {A q : Nat} (hq : LibPrimePow.Prime q) (h : ¬ q ∣ A) (e : Nat) :
    ∀ d, d ∣ A → d ∣ q ^ e → d = 1 := fun d h1 h2 => LibPrimePow.cop_pow hq h e d h2 h1

/-- **No number 3^a 5^b 7^c is perfect.** -/
theorem not_perfect_357 (a b c : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 7 ^ c)) ≠ 2 * ((3 ^ a * (5 ^ b * 7 ^ c) : Nat) : Int) := fun h => by
  have h35 : (3 : Nat) ≠ 5 := by decide
  have h37 : (3 : Nat) ≠ 7 := by decide
  have h57 : (5 : Nat) ≠ 7 := by decide
  -- a = 0: two prime factors
  have two : ∀ (b c : Nat), LibDivFun.sig intR 1 (5 ^ b * 7 ^ c) ≠ 2 * ((5 ^ b * 7 ^ c : Nat) : Int) :=
    fun b c => two_primes_not_perfect p5 p7 h57 (by decide) (by decide) b c
  have hpa := LibMobiusPow.pw_pos (show 0 < 3 by decide) a
  have hqb := LibMobiusPow.pw_pos (show 0 < 5 by decide) b
  have hrc := LibMobiusPow.pw_pos (show 0 < 7 by decide) c
  have hmul : LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 7 ^ c))
      = LibDivFun.sig intR 1 (3 ^ a) * (LibDivFun.sig intR 1 (5 ^ b) * LibDivFun.sig intR 1 (7 ^ c)) := by
    rw [LibASigmaHecke.sig_mul_cop 1 hpa (Nat.mul_pos hqb hrc) (cop_pow_mul p3 p5 p7 h35 h37 a b c),
      LibASigmaHecke.sig_mul_cop 1 hqb hrc (LibATwoPrimes.cop_two_pows p5 p7 h57 b c)]
  obtain ⟨A, hA⟩ := LibASigmaSub.sig_nn 1 (3 ^ a)
  obtain ⟨B, hB⟩ := LibASigmaSub.sig_nn 1 (5 ^ b)
  obtain ⟨C, hC⟩ := LibASigmaSub.sig_nn 1 (7 ^ c)
  have h0 := h
  rw [hmul, hA, hB, hC] at h
  have hN : A * (B * C) = 2 * (3 ^ a * (5 ^ b * 7 ^ c)) := Int.ofNat.inj h
  -- N is odd
  obtain ⟨S, hS⟩ : ∃ S, 3 ^ a * (5 ^ b * 7 ^ c) = 2 * S + 1 :=
    odd_mul' (odd_pow' 1 a) (odd_mul' (odd_pow' 2 b) (odd_pow' 3 c))
  cases LibASigmaOddSq.parity a with
  | inr ho =>
    obtain ⟨j, hj⟩ := ho
    obtain ⟨Z, ⟨z, hz⟩, e4⟩ := LibASigmaMod4.sig_m43_odd (R := 0) p3 rfl j
    rw [← hj, hA, hz] at e4
    have hA4 : A = 4 * z := Int.ofNat.inj e4
    rw [hA4, hS] at hN
    exact mod_ne 4 (r := 0) (s := 2) (by decide) (by decide) (by decide) (z * (B * C)) S
      ((Nat.add_zero _).trans (by rw [← hN.trans (by lib_nat : 2 * (2 * S + 1) = 4 * S + 2)]; lib_nat))
  | inl he =>
    obtain ⟨j, hj⟩ := he
    cases j with
    | zero =>
      subst hj
      rw [show 3 ^ (2 * 0) * (5 ^ b * 7 ^ c) = 5 ^ b * 7 ^ c from Nat.one_mul _] at h0
      exact two b c h0
    | succ j =>
      subst hj
      -- 2A + 1 = 3 · 9^(j+1)
      have hcl := LibAOddPerfectList.closed_nat (P := 2) p3 (2 * (j + 1)) A hA
      rw [pow3_even] at hcl
      have hcl' : 2 * A + 1 = 3 * 9 ^ (j + 1) := hcl
      -- A is odd
      obtain ⟨Z, ⟨z, hz⟩, eo⟩ := LibASigmaParity.sig_odd_pp p3
        (fun ⟨k, hk⟩ => mod_ne 2 (r := 0) (s := 1) (by decide) (by decide) (by decide) k 1 (by rw [← hk]))
        1 (2 * (j + 1))
      rw [hA, hz] at eo
      have hAo : A = 2 * (j + 1 + z) + 1 := by
        have := Int.ofNat.inj eo
        rw [this]; lib_nat
      have n2 : ¬ 2 ∣ A := not_dvd_of_mod 2 (by decide) (by decide) (by decide) ⟨_, hAo⟩
      have n3 : ¬ 3 ∣ A := fun ⟨k, hk⟩ => by
        rw [hk] at hcl'
        exact mod_ne 3 (r := 1) (s := 0) (by decide) (by decide) (by decide) (2 * k) (9 ^ (j + 1))
          ((by lib_nat : 3 * (2 * k) + 1 = 2 * (3 * k) + 1).trans (hcl'.trans (Nat.add_zero _).symm))
      have n5 : ¬ 5 ∣ A := fun ⟨k, hk⟩ => by
        rw [hk] at hcl'
        obtain ⟨t, ht⟩ := pow9_mod5 (j + 1)
        have e10 : 5 * (2 * k) + 1 = 3 * 9 ^ (j + 1) := (by lib_nat : 5 * (2 * k) + 1 = 2 * (5 * k) + 1).trans hcl'
        cases ht with
        | inl h3 => exact mod_ne 5 (r := 1) (s := 3) (by decide) (by decide) (by decide) _ t (e10.trans h3)
        | inr h2 => exact mod_ne 5 (r := 1) (s := 2) (by decide) (by decide) (by decide) _ t (e10.trans h2)
      have n7 : ¬ 7 ∣ A := fun ⟨k, hk⟩ => by
        rw [hk] at hcl'
        obtain ⟨t, ht⟩ := pow9_mod7 (j + 1)
        have e14 : 7 * (2 * k) + 1 = 3 * 9 ^ (j + 1) := (by lib_nat : 7 * (2 * k) + 1 = 2 * (7 * k) + 1).trans hcl'
        cases ht with
        | inl h3 => exact mod_ne 7 (r := 1) (s := 3) (by decide) (by decide) (by decide) _ t (e14.trans h3)
        | inr h => cases h with
          | inl h6 => exact mod_ne 7 (r := 1) (s := 6) (by decide) (by decide) (by decide) _ t (e14.trans h6)
          | inr h5 => exact mod_ne 7 (r := 1) (s := 5) (by decide) (by decide) (by decide) _ t (e14.trans h5)
      have hcop : ∀ d, d ∣ A → d ∣ 2 * (3 ^ (2 * (j + 1)) * (5 ^ b * 7 ^ c)) → d = 1 :=
        LibCRTList.cop_mul (fun d h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 n2 1 d (by
            show d ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
          (LibCRTList.cop_mul (cop_of_not_dvd p3 n3 _)
            (LibCRTList.cop_mul (cop_of_not_dvd p5 n5 _) (cop_of_not_dvd p7 n7 _)))
      have hA1 : A = 1 := hcop A ⟨1, (Nat.mul_one A).symm⟩ ⟨B * C, hN.symm⟩
      rw [hA1] at hcl'
      obtain ⟨X, hX⟩ := Nat.le.dest (LibMobiusPow.pw_pos (show 0 < 9 by decide) j)
      have e27 : 3 * 9 ^ (j + 1) = (27 * X + 24) + 3 := by
        show 3 * (9 ^ j * 9) = _; rw [← hX]; lib_nat
      rw [e27] at hcl'
      exact LibASigmaPrime.ne_zero_sum (d := 24) (N := 27 * X) (by decide)
        ((by lib_nat : 24 + 27 * X = 27 * X + 24).trans (add_cancel_r 3 _ 0 hcl'.symm))

end LibAOddPerfect357

#print axioms LibAOddPerfect357.add_cancel_r
#print axioms LibAOddPerfect357.mod_ne
#print axioms LibAOddPerfect357.pow3_even
#print axioms LibAOddPerfect357.pow9_mod5
#print axioms LibAOddPerfect357.pow9_mod7
#print axioms LibAOddPerfect357.not_perfect_357

#print axioms LibAOddPerfect357.odd_pow'
#print axioms LibAOddPerfect357.odd_mul'
#print axioms LibAOddPerfect357.not_dvd_of_mod
#print axioms LibAOddPerfect357.p3
#print axioms LibAOddPerfect357.p5
#print axioms LibAOddPerfect357.p7
#print axioms LibAOddPerfect357.cop_of_not_dvd
