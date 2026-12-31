/-
  lib/AOddPerfect371117.lean — T46 shared library (no perfect number of the form 3^a 7^b 11^c 17^d):
    euler3        in an Euler shape whose entry is 3 mod 4, that entry has even exponent
    c_zero        σ(3^a 7^b 11^c 17^d) = 2 · 3^a 7^b 11^c 17^d  ⇒  c = 0
                  (Euler: c = 2j; C = σ(11^(2j)) divides 2n and is prime to 2, 3 (order 2), 11, 17 (order 16),
                   so C = 7^i; 10 · 7^i + 1 = 11^(2j+1) forces i = 0 (AExp117), hence j = 0)
    not_perfect_371117   then Sylvester (three prime factors) finishes
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp117
import lib.ASigOrdPar
import lib.AOddEuler
import lib.ANoOddPerfect3

namespace LibAOddPerfect371117
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibAOddPerfect357 LibASigOrdPar

theorem p7 : LibPrimePow.Prime 7 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p17 : LibPrimePow.Prime 17 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem not_special3 {x : Nat × Nat} (R : Nat) (hx : x.1 + 1 = 4 * R + 3) : ¬ special x := fun hs => by
  obtain ⟨R', hR'⟩ := hs.1
  exact mod_ne 4 (r := 3) (s := 1) (by decide) (by decide) (by decide) R R' (hx.symm.trans hR')

theorem euler3 {x : Nat × Nat} {L : List (Nat × Nat)} (R : Nat) (hx : x.1 + 1 = 4 * R + 3) (h : eulerP (x :: L)) :
    evenE x ∧ eulerP L := by
  cases h with
  | inl hs => exact absurd hs.1 (not_special3 R hx)
  | inr hs => exact hs

def L4 (a b c d : Nat) : List (Nat × Nat) := [(2, a), (6, b), (10, c), (16, d)]

theorem nval4 (a b c d : Nat) : nval (L4 a b c d) = 3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d)) := by
  show 3 ^ a * (7 ^ b * (11 ^ c * (17 ^ d * 1))) = _; rw [Nat.mul_one]

theorem c_zero (a b c d : Nat)
    (h : LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d))) = 2 * ((3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d)) : Nat) : Int)) :
    c = 0 := by
  have hp : primesP (L4 a b c d) := ⟨LibASigOrdPar.p3, p7, LibASigOrdPar.p11, p17, trivial⟩
  have hd : distinctP (L4 a b c d) :=
    ⟨⟨(by decide : (6 : Nat) ≠ 2), (by decide : (10 : Nat) ≠ 2), (by decide : (16 : Nat) ≠ 2), trivial⟩, ⟨(by decide : (10 : Nat) ≠ 6), (by decide : (16 : Nat) ≠ 6), trivial⟩, ⟨(by decide : (16 : Nat) ≠ 10), trivial⟩, trivial, trivial⟩
  have ho : oddsP (L4 a b c d) := ⟨⟨1, rfl⟩, ⟨3, rfl⟩, ⟨5, rfl⟩, ⟨8, rfl⟩, trivial⟩
  rw [← nval4] at h
  have he := euler_form _ hp hd ho h
  have he2 := (euler3 0 rfl he).2
  have he3 := (euler3 1 rfl he2).2
  obtain ⟨⟨j, hj⟩, _⟩ := euler3 2 rfl he3
  have hj' : c = 2 * j := hj
  obtain ⟨S, hS⟩ := sig_nat (nval (L4 a b c d))
  have hS2 : S = 2 * nval (L4 a b c d) := by rw [hS] at h; exact Int.ofNat.inj h
  obtain ⟨A, S1, _, h1, e1⟩ := sig_split _ _ hp hd S hS
  obtain ⟨B, S2, _, h2, e2⟩ := sig_split _ _ hp.2 hd.2 S1 h1
  obtain ⟨C, S3, hC, _, e3⟩ := sig_split _ _ hp.2.2 hd.2.2 S2 h2
  have hC' : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (C : Int) := by rw [← hj']; exact hC
  -- C divides 7^b · (2 · (3^a · (11^c · 17^d)))
  have hdiv : C ∣ 7 ^ b * (2 * (3 ^ a * (11 ^ c * 17 ^ d))) := ⟨A * (B * S3), by
    have := hS2.symm.trans (e1.trans (by rw [e2, e3]))
    rw [nval4] at this
    rw [show 7 ^ b * (2 * (3 ^ a * (11 ^ c * 17 ^ d))) = 2 * (3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d))) by
      generalize 3 ^ a = X; generalize 7 ^ b = Y; generalize 11 ^ c = Z; generalize 17 ^ d = W; lib_nat, this]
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
  have hcop : ∀ e, e ∣ C → e ∣ 2 * (3 ^ a * (11 ^ c * 17 ^ d)) → e = 1 :=
    LibCRTList.cop_mul (fun e h1 h2 => LibPrimePow.cop_pow LibMultUnique.prime2 hodd 1 e (by
        show e ∣ 1 * 2; rw [Nat.one_mul]; exact h2) h1)
      (LibCRTList.cop_mul (cop_of_not_dvd LibASigOrdPar.p3 (no3_sig11 j C hC') a)
        (LibCRTList.cop_mul (cop_of_not_dvd LibASigOrdPar.p11 n11 c) (cop_of_not_dvd p17 (no17_sig11 j C hC') d)))
  obtain ⟨i, _, hi⟩ := LibMobiusPow.dvd_prime_pow p7 b C (LibGcd.gauss hcop hdiv)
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

/-- **No number 3^a 7^b 11^c 17^d is perfect.** -/
theorem not_perfect_371117 (a b c d : Nat) :
    LibDivFun.sig intR 1 (3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d))) ≠ 2 * ((3 ^ a * (7 ^ b * (11 ^ c * 17 ^ d)) : Nat) : Int) :=
  fun h => by
    have hc := c_zero a b c d h
    subst hc
    have e : 3 ^ a * (7 ^ b * (11 ^ 0 * 17 ^ d)) = 3 ^ a * (7 ^ b * 17 ^ d) := by
      rw [show 11 ^ 0 * 17 ^ d = 17 ^ d from Nat.one_mul _]
    rw [e] at h
    exact LibANoOddPerfect3.no_odd_perfect3 LibASigOrdPar.p3 p7 p17 (by decide) (by decide) (by decide) a b d h

end LibAOddPerfect371117

#print axioms LibAOddPerfect371117.euler3
#print axioms LibAOddPerfect371117.c_zero
#print axioms LibAOddPerfect371117.not_perfect_371117

#print axioms LibAOddPerfect371117.p7
#print axioms LibAOddPerfect371117.p17
#print axioms LibAOddPerfect371117.not_special3
#print axioms LibAOddPerfect371117.nval4
