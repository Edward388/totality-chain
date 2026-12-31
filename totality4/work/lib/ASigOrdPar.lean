/-
  lib/ASigOrdPar.lean — T46 shared library (a prime of even multiplicative order never divides σ(p^(2j))):
    odd_md            md (2T) (2j + 1) = 2r + 1 with r < T
    pow_odd_ne_one    p^(2(N+1)) ≡ 1 (mod q) and p^(2r+1) ≢ 1 (mod q) for r ≤ N (one Boolean table)
                      ⇒  p^(2j+1) ≢ 1 (mod q) for every j
    no_dvd_sig_even   under the same table, q ∤ σ(p^(2j)) for every j   ((p - 1) σ(p^(2j)) + 1 = p^(2j+1))
    examples          7 ∤ σ(3^(2j)), 17 ∤ σ(3^(2j)), 3 ∤ σ(11^(2j)), 17 ∤ σ(11^(2j))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectList
import lib.APowCycle
import lib.AOddPerfect357

namespace LibASigOrdPar
open DetChain LibInt LibMod LibAPowCycle LibAOddPerfectList

theorem odd_md (T j : Nat) (hT : 0 < T) : ∃ r, r < T ∧ md (2 * T) (2 * j + 1) = 2 * r + 1 := by
  have h2T : 0 < 2 * T := Nat.mul_pos (by decide) hT
  have s := spec (2 * T) (2 * j + 1)
  have hl := md_lt h2T (2 * j + 1)
  cases LibASigmaOddSq.parity (md (2 * T) (2 * j + 1)) with
  | inl he =>
    obtain ⟨c, hc⟩ := he
    rw [hc] at s
    exact absurd (s.trans (by lib_nat : 2 * T * dv (2 * T) (2 * j + 1) + 2 * c = 2 * (T * dv (2 * T) (2 * j + 1) + c)))
      (fun h => LibAOddPerfect357.mod_ne 2 (r := 0) (s := 1) (by decide) (by decide) (by decide) _ j h.symm)
  | inr ho =>
    obtain ⟨r, hr⟩ := ho
    refine ⟨r, ?_, hr⟩
    rw [hr] at hl
    cases Nat.lt_or_ge r T with
    | inl h => exact h
    | inr h =>
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.le_succ _)) hl) (Nat.lt_irrefl _)

/-- **No odd power is 1 when the order is even (table form).** -/
theorem pow_odd_ne_one {a q N : Nat} (hq : 1 < q) (hT : a ^ (2 * (N + 1)) % q = 1)
    (htab : allBelow (fun r => !(Nat.beq (a ^ (2 * r + 1) % q) 1)) N = true) (j : Nat) :
    md q (a ^ (2 * j + 1)) ≠ 1 := fun h => by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  have hT' : md q (a ^ (2 * (N + 1))) = 1 := (md_eq_mod hq0 _).trans hT
  obtain ⟨r, hr, e⟩ := odd_md (N + 1) j (Nat.succ_pos N)
  rw [pow_period hq hT' (2 * j + 1), e, md_eq_mod hq0] at h
  have hf := allBelow_spec _ N htab r (Nat.le_of_lt_succ hr)
  rw [h] at hf
  exact Bool.noConfusion hf

/-- **q ∤ σ(p^(2j)) when p has even order mod q.** -/
theorem no_dvd_sig_even {P q N : Nat} (hp : LibPrimePow.Prime (P + 1)) (hq : 1 < q)
    (hT : (P + 1) ^ (2 * (N + 1)) % q = 1)
    (htab : allBelow (fun r => !(Nat.beq ((P + 1) ^ (2 * r + 1) % q) 1)) N = true) (j S : Nat)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ (2 * j)) = (S : Int)) : ¬ q ∣ S := fun ⟨k, hk⟩ => by
  have hc := closed_nat hp (2 * j) S hS
  have e : (P + 1) ^ (2 * j + 1) = q * (P * k) + 1 := by
    show (P + 1) ^ (2 * j) * (P + 1) = _
    rw [Nat.mul_comm, ← hc, hk]; generalize P = u; lib_nat
  exact pow_odd_ne_one hq hT htab j ((md_unique hq e).1)

theorem p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem no7_sig3 (j S : Nat) (hS : LibDivFun.sig intR 1 (3 ^ (2 * j)) = (S : Int)) : ¬ 7 ∣ S :=
  no_dvd_sig_even (P := 2) (N := 2) p3 (by decide) (by decide) (by decide) j S hS

theorem no17_sig3 (j S : Nat) (hS : LibDivFun.sig intR 1 (3 ^ (2 * j)) = (S : Int)) : ¬ 17 ∣ S :=
  no_dvd_sig_even (P := 2) (N := 7) p3 (by decide) (by decide) (by decide) j S hS

theorem no3_sig11 (j S : Nat) (hS : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (S : Int)) : ¬ 3 ∣ S :=
  no_dvd_sig_even (P := 10) (N := 0) p11 (by decide) (by decide) (by decide) j S hS

theorem no17_sig11 (j S : Nat) (hS : LibDivFun.sig intR 1 (11 ^ (2 * j)) = (S : Int)) : ¬ 17 ∣ S :=
  no_dvd_sig_even (P := 10) (N := 7) p11 (by decide) (by decide) (by decide) j S hS

end LibASigOrdPar

#print axioms LibASigOrdPar.odd_md
#print axioms LibASigOrdPar.no_dvd_sig_even
#print axioms LibASigOrdPar.no7_sig3
#print axioms LibASigOrdPar.no17_sig11

#print axioms LibASigOrdPar.pow_odd_ne_one
#print axioms LibASigOrdPar.p3
#print axioms LibASigOrdPar.p11
#print axioms LibASigOrdPar.no17_sig3
#print axioms LibASigOrdPar.no3_sig11
