/-
  lib/AOddPerfect37.lean — T46 shared library (no perfect number 3^a 7^b 11^c 13^d or 3^a 7^b 13^c 17^d):
    no13_sig11, no13_sig7, no17_sig7     even-order tables (ASigOrdPar): 13 ∤ σ(11^(2j)), 13, 17 ∤ σ(7^(2j))
    c_zero_13            3^a 7^b 11^c 13^d perfect  ⇒  c = 0   (as in AOddPerfect371117, with 13 for 17)
    b_zero               3^a 7^b 13^c 17^d perfect  ⇒  b = 0
                         (Euler: b = 2k; B = σ(7^(2k)) is prime to 2, 7, 13 and 17, so B = 3^t; 6 · 3^t + 1 = 7^(2k+1)
                          forces t = 0 (AExp73), hence k = 0)
    not_perfect_371113, not_perfect_371317     then Sylvester (three prime factors)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect371117
import lib.AExp73

namespace LibAOddPerfect37
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibAOddPerfect357 LibASigOrdPar LibAOddPerfect371117

theorem p13 : LibPrimePow.Prime 13 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem no13_sig11 (j S : Nat) (hS : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (S : Int)) : ¬ 13 ∣ S :=
  no_dvd_sig_even (P := 10) (N := 5) LibASigOrdPar.p11 (by decide) (by decide) (by decide) j S hS

theorem no13_sig7 (j S : Nat) (hS : LibDivFun.sig intR 1 (7 ^ (2 * j)) = (S : Int)) : ¬ 13 ∣ S :=
  no_dvd_sig_even (P := 6) (N := 5) LibAOddPerfect357.p7 (by decide) (by decide) (by decide) j S hS

theorem no17_sig7 (j S : Nat) (hS : LibDivFun.sig intR 1 (7 ^ (2 * j)) = (S : Int)) : ¬ 17 ∣ S :=
  no_dvd_sig_even (P := 6) (N := 7) LibAOddPerfect357.p7 (by decide) (by decide) (by decide) j S hS

def M4 (a b c d : Nat) : List (Nat × Nat) := [(2, a), (6, b), (10, c), (12, d)]

theorem nvalM (a b c d : Nat) : nval (M4 a b c d) = 3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d)) := by
  show 3 ^ a * (7 ^ b * (11 ^ c * (13 ^ d * 1))) = _; rw [Nat.mul_one]

theorem c_zero_13 (a b c d : Nat)
    (h : LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d))) = 2 * ((3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d)) : Nat) : Int)) :
    c = 0 := by
  have hp : primesP (M4 a b c d) := ⟨LibASigOrdPar.p3, LibAOddPerfect357.p7, LibASigOrdPar.p11, p13, trivial⟩
  have hd : distinctP (M4 a b c d) :=
    ⟨⟨(by decide : (6 : Nat) ≠ 2), (by decide : (10 : Nat) ≠ 2), (by decide : (12 : Nat) ≠ 2), trivial⟩, ⟨(by decide : (10 : Nat) ≠ 6), (by decide : (12 : Nat) ≠ 6), trivial⟩, ⟨(by decide : (12 : Nat) ≠ 10), trivial⟩, trivial, trivial⟩
  have ho : oddsP (M4 a b c d) := ⟨⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, trivial⟩
  rw [← nvalM] at h
  have he := euler_form _ hp hd ho h
  have he2 := (euler3 0 rfl he).2
  have he3 := (euler3 1 rfl he2).2
  obtain ⟨⟨j, hj⟩, _⟩ := euler3 2 rfl he3
  have hj' : c = 2 * j := hj
  obtain ⟨S, hS⟩ := sig_nat (nval (M4 a b c d))
  have hS2 : S = 2 * nval (M4 a b c d) := by rw [hS] at h; exact Int.ofNat.inj h
  obtain ⟨A, S1, _, h1, e1⟩ := sig_split _ _ hp hd S hS
  obtain ⟨B, S2, _, h2, e2⟩ := sig_split _ _ hp.2 hd.2 S1 h1
  obtain ⟨C, S3, hC, _, e3⟩ := sig_split _ _ hp.2.2 hd.2.2 S2 h2
  have hC' : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (C : Int) := by rw [← hj']; exact hC
  -- C divides 7^b · (2 · (3^a · (11^c · 13^d)))
  have hdiv : C ∣ 7 ^ b * (2 * (3 ^ a * (11 ^ c * 13 ^ d))) := ⟨A * (B * S3), by
    have := hS2.symm.trans (e1.trans (by rw [e2, e3]))
    rw [nvalM] at this
    rw [show 7 ^ b * (2 * (3 ^ a * (11 ^ c * 13 ^ d))) = 2 * (3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d))) by
      generalize 3 ^ a = X; generalize 7 ^ b = Y; generalize 11 ^ c = Z; generalize 13 ^ d = W; lib_nat, this]
    generalize A = u; generalize B = v; generalize C = w; generalize S3 = t; lib_nat⟩
  have hodd : ¬ 2 ∣ C := by
    cases sig_par LibASigOrdPar.p11 (not2 (P := 10) ⟨5, rfl⟩) (2 * j) C hC' with
    | inl hh => obtain ⟨u, hu⟩ := hh.2; exact not_dvd_of_mod 2 (by decide) (by decide) (by decide) ⟨u, hu⟩
    | inr hh => obtain ⟨u, hu⟩ := hh.1; exact absurd hu (fun e => two_ne_odd j u e)
  have hcl := closed_nat LibASigOrdPar.p11 (2 * j) C hC'
  have n11 : ¬ 11 ∣ C := fun ⟨k, hk⟩ => by
    rw [hk] at hcl
    exact mod_ne 11 (r := 1) (s := 0) (by decide) (by decide) (by decide) (10 * k) (11 ^ (2 * j))
      ((by lib_nat : 11 * (10 * k) + 1 = 10 * (11 * k) + 1).trans hcl)
  have hcop : ∀ e, e ∣ C → e ∣ 2 * (3 ^ a * (11 ^ c * 13 ^ d)) → e = 1 :=
    LibCRTList.cop_mul (fun e h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 hodd 1 e (by
        show e ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
      (LibCRTList.cop_mul (cop_of_not_dvd LibASigOrdPar.p3 (no3_sig11 j C hC') a)
        (LibCRTList.cop_mul (cop_of_not_dvd LibASigOrdPar.p11 n11 c) (cop_of_not_dvd p13 (no13_sig11 j C hC') d)))
  obtain ⟨i, _, hi⟩ := LibMobiusPow.dvd_prime_pow LibAOddPerfect357.p7 b C (LibGcd.gauss hcop hdiv)
  have e11 : 11 ^ (2 * j + 1) = 10 * 7 ^ i + 1 := by
    show 11 ^ (2 * j) * 11 = _; rw [Nat.mul_comm, ← hcl, hi]
  have hi0 := LibAExp117.i_eq0 i _ e11
  rw [hi0] at e11
  cases j with
  | zero => exact hj'
  | succ j =>
    have e : 11 ^ (2 * (j + 1) + 1) = 1331 * 11 ^ (2 * j) + 0 := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by lib_nat, LibAPowCycle.pow_add_n]
      generalize 11 ^ (2 * j) = X; show X * (1 * 11 * 11 * 11) = _; lib_nat
    exact absurd (e.symm.trans e11) (mod_ne 1331 (r := 0) (s := 11) (by decide) (by decide) (by decide) _ 0)

/-- **No number 3^a 7^b 11^c 13^d is perfect.** -/
theorem not_perfect_371113 (a b c d : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d))) ≠ 2 * ((3 ^ a * (7 ^ b * (11 ^ c * 13 ^ d)) : Nat) : Int) :=
  fun h => by
    have hc := c_zero_13 a b c d h
    subst hc
    have e : 3 ^ a * (7 ^ b * (11 ^ 0 * 13 ^ d)) = 3 ^ a * (7 ^ b * 13 ^ d) := by
      rw [show 11 ^ 0 * 13 ^ d = 13 ^ d from Nat.one_mul _]
    rw [e] at h
    exact LibANoOddPerfect3.no_odd_perfect3 LibASigOrdPar.p3 LibAOddPerfect357.p7 p13 (by decide) (by decide) (by decide) a b d h

def N4 (a b c d : Nat) : List (Nat × Nat) := [(2, a), (6, b), (12, c), (16, d)]

theorem nvalN (a b c d : Nat) : nval (N4 a b c d) = 3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d)) := by
  show 3 ^ a * (7 ^ b * (13 ^ c * (17 ^ d * 1))) = _; rw [Nat.mul_one]

theorem b_zero (a b c d : Nat)
    (h : LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d))) = 2 * ((3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d)) : Nat) : Int)) :
    b = 0 := by
  have hp : primesP (N4 a b c d) := ⟨LibASigOrdPar.p3, LibAOddPerfect357.p7, p13, p17, trivial⟩
  have hd : distinctP (N4 a b c d) :=
    ⟨⟨(by decide : (6 : Nat) ≠ 2), (by decide : (12 : Nat) ≠ 2), (by decide : (16 : Nat) ≠ 2), trivial⟩,
     ⟨(by decide : (12 : Nat) ≠ 6), (by decide : (16 : Nat) ≠ 6), trivial⟩, ⟨(by decide : (16 : Nat) ≠ 12), trivial⟩,
     trivial, trivial⟩
  have ho : oddsP (N4 a b c d) := ⟨⟨1, rfl⟩, ⟨3, rfl⟩, ⟨6, rfl⟩, ⟨8, rfl⟩, trivial⟩
  rw [← nvalN] at h
  have he := euler_form _ hp hd ho h
  have he2 := (euler3 0 rfl he).2
  obtain ⟨⟨k, hk⟩, _⟩ := euler3 1 rfl he2
  have hk' : b = 2 * k := hk
  obtain ⟨S, hS⟩ := sig_nat (nval (N4 a b c d))
  have hS2 : S = 2 * nval (N4 a b c d) := by rw [hS] at h; exact Int.ofNat.inj h
  obtain ⟨A, S1, _, h1, e1⟩ := sig_split _ _ hp hd S hS
  obtain ⟨B, S2, hB, _, e2⟩ := sig_split _ _ hp.2 hd.2 S1 h1
  have hB' : LibDivFun.sig intR 1 (7 ^ (2 * k)) = (B : Int) := by rw [← hk']; exact hB
  have hdiv : B ∣ 3 ^ a * (2 * (7 ^ b * (13 ^ c * 17 ^ d))) := ⟨A * S2, by
    have := hS2.symm.trans (e1.trans (by rw [e2]))
    rw [nvalN] at this
    rw [show 3 ^ a * (2 * (7 ^ b * (13 ^ c * 17 ^ d))) = 2 * (3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d))) by
      generalize 3 ^ a = X; generalize 7 ^ b = Y; generalize 13 ^ c = Z; generalize 17 ^ d = W; lib_nat, this]
    generalize A = u; generalize B = v; generalize S2 = t; lib_nat⟩
  have hodd : ¬ 2 ∣ B := by
    cases sig_par LibAOddPerfect357.p7 (not2 (P := 6) ⟨3, rfl⟩) (2 * k) B hB' with
    | inl hh => obtain ⟨u, hu⟩ := hh.2; exact not_dvd_of_mod 2 (by decide) (by decide) (by decide) ⟨u, hu⟩
    | inr hh => obtain ⟨u, hu⟩ := hh.1; exact absurd hu (fun e => two_ne_odd k u e)
  have hcl := closed_nat LibAOddPerfect357.p7 (2 * k) B hB'
  have n7 : ¬ 7 ∣ B := fun ⟨m, hm⟩ => by
    rw [hm] at hcl
    exact mod_ne 7 (r := 1) (s := 0) (by decide) (by decide) (by decide) (6 * m) (7 ^ (2 * k))
      ((by lib_nat : 7 * (6 * m) + 1 = 6 * (7 * m) + 1).trans hcl)
  have hcop : ∀ e, e ∣ B → e ∣ 2 * (7 ^ b * (13 ^ c * 17 ^ d)) → e = 1 :=
    LibCRTList.cop_mul (fun e h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 hodd 1 e (by
        show e ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
      (LibCRTList.cop_mul (cop_of_not_dvd LibAOddPerfect357.p7 n7 b)
        (LibCRTList.cop_mul (cop_of_not_dvd p13 (no13_sig7 k B hB') c) (cop_of_not_dvd p17 (no17_sig7 k B hB') d)))
  obtain ⟨t, _, ht⟩ := LibMobiusPow.dvd_prime_pow LibASigOrdPar.p3 a B (LibGcd.gauss hcop hdiv)
  have e7 : 7 ^ (2 * k + 1) = 6 * 3 ^ t + 1 := by
    show 7 ^ (2 * k) * 7 = _; rw [Nat.mul_comm, ← hcl, ht]
  have ht0 := LibAExp73.t_eq0 t _ e7
  rw [ht0] at e7
  cases k with
  | zero => exact hk'
  | succ k =>
    have e : 7 ^ (2 * (k + 1) + 1) = 343 * 7 ^ (2 * k) + 0 := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by lib_nat, LibAPowCycle.pow_add_n]
      generalize 7 ^ (2 * k) = X; show X * (1 * 7 * 7 * 7) = _; lib_nat
    exact absurd (e.symm.trans e7) (mod_ne 343 (r := 0) (s := 7) (by decide) (by decide) (by decide) _ 0)

/-- **No number 3^a 7^b 13^c 17^d is perfect.** -/
theorem not_perfect_371317 (a b c d : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d))) ≠ 2 * ((3 ^ a * (7 ^ b * (13 ^ c * 17 ^ d)) : Nat) : Int) :=
  fun h => by
    have hb := b_zero a b c d h
    subst hb
    have e : 3 ^ a * (7 ^ 0 * (13 ^ c * 17 ^ d)) = 3 ^ a * (13 ^ c * 17 ^ d) := by
      rw [show 7 ^ 0 * (13 ^ c * 17 ^ d) = 13 ^ c * 17 ^ d from Nat.one_mul _]
    rw [e] at h
    exact LibANoOddPerfect3.no_odd_perfect3 LibASigOrdPar.p3 p13 p17 (by decide) (by decide) (by decide) a c d h

end LibAOddPerfect37

#print axioms LibAOddPerfect37.c_zero_13
#print axioms LibAOddPerfect37.not_perfect_371113
#print axioms LibAOddPerfect37.b_zero
#print axioms LibAOddPerfect37.not_perfect_371317

#print axioms LibAOddPerfect37.p13
#print axioms LibAOddPerfect37.no13_sig11
#print axioms LibAOddPerfect37.no13_sig7
#print axioms LibAOddPerfect37.no17_sig7
#print axioms LibAOddPerfect37.nvalM
#print axioms LibAOddPerfect37.nvalN
