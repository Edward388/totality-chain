/-
  lib/AOddPerfect3511.lean — T46 shared library (no perfect number of the form 3^a 5^b 11^c):
    no4               X Y = 2 N with N odd and 4 | X is impossible
    not_perfect_3511  σ(3^a 5^b 11^c) ≠ 2 · 3^a 5^b 11^c
      (c odd: 4 | σ(11^c) since 11 ≡ 3 mod 4; c = 0: two prime factors;
       c = 2l + 2: C = σ(11^c) is odd, C ≡ 1 mod 11, 10 C + 1 = 11 · 121^(l+1) ≡ 2 mod 3, so C is prime to 2, 3, 11,
       divides 5^b, C = 5^y, and 11^(c+1) = 2 · 5^(y+1) + 1 contradicts AExp115.n_le1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect357
import lib.AExp115

namespace LibAOddPerfect3511
open DetChain LibInt LibMod LibAOddPerfect3 LibAOddPerfect4 LibAOddPerfect357 LibAPowCycle

theorem no4 {X Y N : Nat} (h : X * Y = 2 * N) (hN : ∃ S, N = 2 * S + 1) (h4 : ∃ z, X = 4 * z) : False := by
  obtain ⟨S, hS⟩ := hN; obtain ⟨z, hz⟩ := h4
  rw [hz, hS] at h
  exact mod_ne 4 (r := 0) (s := 2) (by decide) (by decide) (by decide) (z * Y) S
    ((Nat.add_zero _).trans ((by lib_nat : 4 * (z * Y) = 4 * z * Y).trans (h.trans (by lib_nat))))

theorem p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- **No number 3^a 5^b 11^c is perfect.** -/
theorem not_perfect_3511 (a b c : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 11 ^ c)) ≠ 2 * ((3 ^ a * (5 ^ b * 11 ^ c) : Nat) : Int) := fun h => by
  have h35 : (3 : Nat) ≠ 5 := by decide
  have h311 : (3 : Nat) ≠ 11 := by decide
  have h511 : (5 : Nat) ≠ 11 := by decide
  have hpa := LibMobiusPow.pw_pos (show 0 < 3 by decide) a
  have hqb := LibMobiusPow.pw_pos (show 0 < 5 by decide) b
  have hrc := LibMobiusPow.pw_pos (show 0 < 11 by decide) c
  have hmul : LibDivFun.sig intR 1 (3 ^ a * (5 ^ b * 11 ^ c))
      = LibDivFun.sig intR 1 (3 ^ a) * (LibDivFun.sig intR 1 (5 ^ b) * LibDivFun.sig intR 1 (11 ^ c)) := by
    rw [LibASigmaHecke.sig_mul_cop 1 hpa (Nat.mul_pos hqb hrc) (cop_pow_mul p3 p5 p11 h35 h311 a b c),
      LibASigmaHecke.sig_mul_cop 1 hqb hrc (LibATwoPrimes.cop_two_pows p5 p11 h511 b c)]
  obtain ⟨A, hA⟩ := LibASigmaSub.sig_nn 1 (3 ^ a)
  obtain ⟨B, hB⟩ := LibASigmaSub.sig_nn 1 (5 ^ b)
  obtain ⟨C, hC⟩ := LibASigmaSub.sig_nn 1 (11 ^ c)
  have h0 := h
  rw [hmul, hA, hB, hC] at h
  have hN : A * (B * C) = 2 * (3 ^ a * (5 ^ b * 11 ^ c)) := Int.ofNat.inj h
  have hN' : C * (A * B) = 2 * (3 ^ a * (5 ^ b * 11 ^ c)) := by
    rw [← hN]; generalize A = X; generalize B = Y; generalize C = Z; lib_nat
  have hodd : ∃ S, 3 ^ a * (5 ^ b * 11 ^ c) = 2 * S + 1 :=
    odd_mul' (odd_pow' 1 a) (odd_mul' (odd_pow' 2 b) (odd_pow' 5 c))
  cases LibASigmaOddSq.parity c with
  | inr ho =>
    obtain ⟨l, hl⟩ := ho
    obtain ⟨Z, ⟨z, hz⟩, e4⟩ := LibASigmaMod4.sig_m43_odd (R := 2) p11 rfl l
    rw [← hl, hC, hz] at e4
    exact no4 hN' (let ⟨S, hS⟩ := hodd; ⟨S, hS⟩) ⟨z, Int.ofNat.inj e4⟩
  | inl he =>
    obtain ⟨l, hl⟩ := he
    cases l with
    | zero =>
      subst hl
      rw [show 3 ^ a * (5 ^ b * 11 ^ (2 * 0)) = 3 ^ a * 5 ^ b from by
        rw [show 11 ^ (2 * 0) = 1 from rfl, Nat.mul_one]] at h0
      exact two_primes_not_perfect p3 p5 h35 (by decide) (by decide) a b h0
    | succ l =>
      subst hl
      -- 10 C + 1 = 11 · 11^c
      have hcl := LibAOddPerfectList.closed_nat (P := 10) p11 (2 * (l + 1)) C hC
      have e121 : 11 ^ (2 * (l + 1)) = 121 ^ (l + 1) := pow_mul_n 11 2 (l + 1)
      rw [e121] at hcl
      have hcl' : 10 * C + 1 = 11 * 121 ^ (l + 1) := hcl
      -- C is odd
      obtain ⟨Z, ⟨z, hz⟩, eo⟩ := LibASigmaParity.sig_odd_pp p11
        (fun ⟨k, hk⟩ => mod_ne 2 (r := 1) (s := 0) (by decide) (by decide) (by decide) 5 k
          ((show 2 * 5 + 1 = 11 from rfl).trans hk))
        1 (2 * (l + 1))
      rw [hC, hz] at eo
      have hCo : C = 2 * (l + 1 + z) + 1 := by
        have := Int.ofNat.inj eo
        rw [this]; lib_nat
      have n2 : ¬ 2 ∣ C := not_dvd_of_mod 2 (by decide) (by decide) (by decide) ⟨_, hCo⟩
      have m3 : md 3 (11 * 121 ^ (l + 1)) = 2 := by
        rw [← md_mul_r (by decide), pow_one_md (by decide) (by rw [md_eq_mod (by decide)] : md 3 121 = 1)]; decide
      have n3 : ¬ 3 ∣ C := fun ⟨k, hk⟩ => by
        rw [hk] at hcl'
        have : md 3 (11 * 121 ^ (l + 1)) = 1 :=
          (md_unique (n := 3) (r := 1) (q := 10 * k) (by decide) (hcl'.symm.trans (by lib_nat : 10 * (3 * k) + 1 = 3 * (10 * k) + 1))).1
        rw [m3] at this; exact absurd this (by decide)
      have n11 : ¬ 11 ∣ C := fun ⟨k, hk⟩ => by
        rw [hk] at hcl'
        exact mod_ne 11 (r := 1) (s := 0) (by decide) (by decide) (by decide) (10 * k) (121 ^ (l + 1))
          ((by lib_nat : 11 * (10 * k) + 1 = 10 * (11 * k) + 1).trans (hcl'.trans (Nat.add_zero _).symm))
      have hcop : ∀ d, d ∣ C → d ∣ 2 * (3 ^ a * 11 ^ (2 * (l + 1))) → d = 1 :=
        LibCRTList.cop_mul (fun d h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 n2 1 d (by
            show d ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
          (LibCRTList.cop_mul (cop_of_not_dvd p3 (fun hd => n3 hd) _) (cop_of_not_dvd p11 n11 _))
      have hdiv : C ∣ 5 ^ b * (2 * (3 ^ a * 11 ^ (2 * (l + 1)))) :=
        ⟨A * B, by rw [hN']; generalize 3 ^ a = X; generalize 5 ^ b = Y; generalize 11 ^ (2 * (l + 1)) = W; lib_nat⟩
      obtain ⟨y, _, hy⟩ := LibMobiusPow.dvd_prime_pow p5 b C (LibGcd.gauss hcop hdiv)
      rw [hy] at hcl'
      have e11 : 11 ^ (2 * (l + 1) + 1) = 2 * 5 ^ (y + 1) + 1 := by
        rw [← e121] at hcl'
        show 11 ^ (2 * (l + 1)) * 11 = 2 * (5 ^ y * 5) + 1
        rw [Nat.mul_comm (11 ^ (2 * (l + 1))) 11, ← hcl']; generalize 5 ^ y = Y; lib_nat
      have hle := LibAExp115.n_le1 _ _ e11
      exact Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (show 2 * (l + 1) + 1 ≤ 0 + 1 from hle))

end LibAOddPerfect3511

#print axioms LibAOddPerfect3511.no4
#print axioms LibAOddPerfect3511.not_perfect_3511

#print axioms LibAOddPerfect3511.p11
