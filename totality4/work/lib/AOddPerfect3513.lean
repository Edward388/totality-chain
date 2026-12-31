/-
  lib/AOddPerfect3513.lean — T46 shared library (no perfect number of the form 3^a 5^b 13^c):
    no_succ_self      x = x + (y + 1) is impossible
    not_perfect_3513  σ(3^a 5^b 13^c) ≠ 2 · 3^a 5^b 13^c
      (a odd: 4 | σ(3^a); a = 0: two prime factors; a = 2j + 2: A = σ(3^a) is prime to 2, 3, 5, so A = 13^s with
       3^(a+1) = 2 · 13^s + 1, hence s ≤ 1 (AExp313) and a = 2, A = 13; then the exact identity
       13 (4B+1)(12C+1) = 845 · 5^b 13^c = 864 · 5^b 13^c + 13 (4B + 12C + 1) is impossible
       (the abundancy 13/9 · 5/4 · 13/12 < 2))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect3511
import lib.AExp313

namespace LibAOddPerfect3513
open DetChain LibInt LibMod LibAOddPerfect3 LibAOddPerfect4 LibAOddPerfect357 LibAOddPerfect3511 LibAPowCycle

theorem no_succ_self {x y : Nat} (h : x = x + (y + 1)) : False :=
  Nat.not_succ_le_self x (Nat.le.intro (k := y) (by
    show x + 1 + y = x
    rw [show x + 1 + y = x + (y + 1) by lib_nat]; exact h.symm))

theorem p13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- **No number 3^a 5^b 13^c is perfect.** -/
theorem not_perfect_3513 (a b c : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 13 ^ c)) ≠ 2 * ((3 ^ a * (5 ^ b * 13 ^ c) : Nat) : Int) := fun h => by
  have h35 : (3 : Nat) ≠ 5 := by decide
  have h313 : (3 : Nat) ≠ 13 := by decide
  have h513 : (5 : Nat) ≠ 13 := by decide
  have hpa := LibMobiusPow.pw_pos (show 0 < 3 by decide) a
  have hqb := LibMobiusPow.pw_pos (show 0 < 5 by decide) b
  have hrc := LibMobiusPow.pw_pos (show 0 < 13 by decide) c
  have hmul : LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 13 ^ c))
      = LibDivFun.sig intR 1 (3 ^ a) * (LibDivFun.sig intR 1 (5 ^ b) * LibDivFun.sig intR 1 (13 ^ c)) := by
    rw [LibASigmaHecke.sig_mul_cop 1 hpa (Nat.mul_pos hqb hrc) (cop_pow_mul p3 p5 p13 h35 h313 a b c),
      LibASigmaHecke.sig_mul_cop 1 hqb hrc (LibATwoPrimes.cop_two_pows p5 p13 h513 b c)]
  obtain ⟨A, hA⟩ := LibASigmaSub.sig_nn 1 (3 ^ a)
  obtain ⟨B, hB⟩ := LibASigmaSub.sig_nn 1 (5 ^ b)
  obtain ⟨C, hC⟩ := LibASigmaSub.sig_nn 1 (13 ^ c)
  have h0 := h
  rw [hmul, hA, hB, hC] at h
  have hN : A * (B * C) = 2 * (3 ^ a * (5 ^ b * 13 ^ c)) := Int.ofNat.inj h
  have hodd : ∃ S, 3 ^ a * (5 ^ b * 13 ^ c) = 2 * S + 1 :=
    odd_mul' (odd_pow' 1 a) (odd_mul' (odd_pow' 2 b) (odd_pow' 6 c))
  cases LibASigmaOddSq.parity a with
  | inr ho =>
    obtain ⟨j, hj⟩ := ho
    obtain ⟨Z, ⟨z, hz⟩, e4⟩ := LibASigmaMod4.sig_m43_odd (R := 0) p3 rfl j
    rw [← hj, hA, hz] at e4
    exact no4 hN hodd ⟨z, Int.ofNat.inj e4⟩
  | inl he =>
    obtain ⟨j, hj⟩ := he
    cases j with
    | zero =>
      subst hj
      rw [show 3 ^ (2 * 0) * (5 ^ b * 13 ^ c) = 5 ^ b * 13 ^ c from Nat.one_mul _] at h0
      exact two_primes_not_perfect p5 p13 h513 (by decide) (by decide) b c h0
    | succ j =>
      subst hj
      have hcl := LibAOddPerfectList.closed_nat (P := 2) p3 (2 * (j + 1)) A hA
      have hcl3 : 2 * A + 1 = 3 * 3 ^ (2 * (j + 1)) := hcl
      have hcl' : 2 * A + 1 = 3 * 9 ^ (j + 1) := by rw [hcl3, pow3_even]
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
      have hcop : ∀ d, d ∣ A → d ∣ 2 * (3 ^ (2 * (j + 1)) * 5 ^ b) → d = 1 :=
        LibCRTList.cop_mul (fun d h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 n2 1 d (by
            show d ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
          (LibCRTList.cop_mul (cop_of_not_dvd p3 n3 _) (cop_of_not_dvd p5 n5 _))
      have hdiv : A ∣ 13 ^ c * (2 * (3 ^ (2 * (j + 1)) * 5 ^ b)) :=
        ⟨B * C, by rw [hN]; generalize 3 ^ (2 * (j + 1)) = X; generalize 5 ^ b = Y; generalize 13 ^ c = W; lib_nat⟩
      obtain ⟨s, _, hs⟩ := LibMobiusPow.dvd_prime_pow p13 c A (LibGcd.gauss hcop hdiv)
      have e3 : 3 ^ (2 * (j + 1) + 1) = 2 * 13 ^ s + 1 := by
        show 3 ^ (2 * (j + 1)) * 3 = _
        rw [Nat.mul_comm, ← hcl3, hs]
      have hs1 := LibAExp313.s_le1 s _ e3
      cases s with
      | zero =>
        have h27 : md 27 (3 ^ (2 * (j + 1) + 1)) = 0 :=
          md_zero_of_dvd (by decide) ⟨9 ^ j, by
            show 3 ^ (2 * j + 2) * 3 = 27 * 9 ^ j
            rw [← pow3_even j]; show 3 ^ (2 * j) * 3 * 3 * 3 = _; generalize 3 ^ (2 * j) = X; lib_nat⟩
        rw [e3] at h27; exact absurd h27 (by decide)
      | succ s =>
        cases s with
        | succ s => exact absurd hs1 (Nat.not_succ_le_self 1 ∘ Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le s))))
        | zero =>
          cases j with
          | succ j =>
            have h243 : md 243 (3 ^ (2 * (j + 1 + 1) + 1)) = 0 :=
              md_zero_of_dvd (by decide) ⟨9 ^ j, by
                show 3 ^ (2 * j + 2 + 2) * 3 = 243 * 9 ^ j
                rw [← pow3_even j]; show 3 ^ (2 * j) * 3 * 3 * 3 * 3 * 3 = _; generalize 3 ^ (2 * j) = X; lib_nat⟩
            rw [e3] at h243; exact absurd h243 (by decide)
          | zero =>
            -- a = 2, A = 13: the size identity
            have hA13 : A = 13 := hs
            rw [hA13] at hN
            have hN13 : 13 * (B * C) = 18 * (5 ^ b * 13 ^ c) := by
              rw [hN]; show 2 * (9 * (5 ^ b * 13 ^ c)) = _; generalize 5 ^ b = U; generalize 13 ^ c = V; lib_nat
            have hBc : 4 * B + 1 = 5 * 5 ^ b := LibAOddPerfectList.closed_nat (P := 4) p5 b B hB
            have hCc : 12 * C + 1 = 13 * 13 ^ c := LibAOddPerfectList.closed_nat (P := 12) p13 c C hC
            have e1 : 13 * ((4 * B + 1) * (12 * C + 1)) = 845 * (5 ^ b * 13 ^ c) := by
              rw [hBc, hCc]; generalize 5 ^ b = U; generalize 13 ^ c = V; lib_nat
            have e2 : 13 * ((4 * B + 1) * (12 * C + 1)) = 48 * (13 * (B * C)) + 13 * (4 * B + 12 * C + 1) := by
              lib_nat
            rw [hN13] at e2
            rw [e1] at e2
            exact no_succ_self (x := 845 * (5 ^ b * 13 ^ c))
              (y := 19 * (5 ^ b * 13 ^ c) + 13 * (4 * B + 12 * C) + 12)
              (e2.trans (by generalize 5 ^ b * 13 ^ c = W; lib_nat))

end LibAOddPerfect3513

#print axioms LibAOddPerfect3513.no_succ_self
#print axioms LibAOddPerfect3513.not_perfect_3513

#print axioms LibAOddPerfect3513.p13
