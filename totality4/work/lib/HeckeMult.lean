/-
  lib/HeckeMult.lean — T46 shared library (G1444, agent1 T51): simultaneous Hecke eigenvectors have multiplicative coefficients.

  a : Nat → R with a_1 = 1 and, for every prime q, hk q (c q) a n = λ_q·a_n for all n (LibHeckeOp):
    hecke_mult   0 < m, no prime divides both m and n  ⇒  a_(m n) = a_m · a_n
  Proof: strong induction on m; split off the full power q^v of a prime q ∣ m (LibVal.vp_spec) and use
  LibHeckeMultPow.mult_pow twice. Primes are LibPrimePow.Prime (1 < q ∧ ∀ d ∣ q, d = 1 ∨ d = q).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMultPow
import lib.Valuation

namespace LibHeckeMult
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeMultPow LibPrimePow LibVal

variable {R : Type} (K : CRing R)

theorem pp_pow (p : Nat) : ∀ r, pp p r = p ^ r
  | 0 => rfl
  | r + 1 => by
    show p * pp p r = p ^ r * p
    rw [pp_pow p r, Nat.mul_comm]

theorem pow_pos' {q : Nat} (hq : 0 < q) : ∀ v, 0 < q ^ v
  | 0 => Nat.zero_lt_succ 0
  | v + 1 => by
    show 0 < q ^ v * q
    have h := Nat.mul_le_mul (pow_pos' hq v) hq
    exact h

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x * y, by rw [hy, hx]; lib_nat⟩

theorem dvd_mul_l {a b : Nat} (h : a ∣ b) (c : Nat) : a ∣ c * b := by
  obtain ⟨x, hx⟩ := h
  exact ⟨c * x, by rw [hx]; lib_nat⟩

theorem hecke_mult_aux (c l : Nat → R) (a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n)) (h1 : a 1 = K.one) :
    ∀ N m n, m ≤ N → 0 < m → (∀ q, Prime q → q ∣ m → ¬ q ∣ n) → a (m * n) = K.mul (a m) (a n)
  | 0, m, _, hmN, hm, _ => absurd (Nat.lt_of_lt_of_le hm hmN) (Nat.lt_irrefl 0)
  | N + 1, m, n, hmN, hm, hcop => by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m0 =>
      cases m0 with
      | zero =>
        rw [show 0 + 1 = 1 from rfl, h1, show 1 * n = n by lib_nat]; lib_ring
      | succ m1 =>
        have hm2 : 2 ≤ m1 + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m1))
        obtain ⟨q, hqP, hqm⟩ := exists_prime_dvd (m1 + 1 + 1) (m1 + 1 + 1) (Nat.le_refl _) hm2
        have hq1 : 1 < q := hqP.1
        have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq1
        obtain ⟨hsp, hqr⟩ := vp_spec hq1 hm
        generalize vp q (m1 + 1 + 1) = v at hsp
        generalize vpRest q (m1 + 1 + 1) = m' at hsp hqr
        -- v ≥ 1
        cases v with
        | zero =>
          rw [show q ^ 0 * m' = m' by show 1 * m' = m'; lib_nat] at hsp
          rw [hsp] at hqm
          exact absurd hqm hqr
        | succ w =>
          have hqn : ¬ q ∣ n := hcop q hqP hqm
          -- m' > 0 and m' < m
          have hm'0 : 0 < m' := by
            cases m' with
            | zero => rw [show q ^ (w + 1) * 0 = 0 by lib_nat] at hsp; exact absurd hsp (fun h => Nat.noConfusion h)
            | succ k => exact Nat.zero_lt_succ k
          have h2 : 2 ≤ q ^ (w + 1) := by
            show 2 ≤ q ^ w * q
            have := Nat.mul_le_mul (pow_pos' hq0 w) hq1
            exact this
          have hlt : m' < m1 + 1 + 1 := by
            rw [hsp]
            have a1 : 2 * m' ≤ q ^ (w + 1) * m' := Nat.mul_le_mul_right m' h2
            have a2 : m' < 2 * m' := by
              rw [show 2 * m' = m' + m' by lib_nat]
              exact Nat.lt_of_lt_of_le (show m' < m' + 1 from Nat.lt_succ_self m') (Nat.add_le_add_left hm'0 m')
            exact Nat.lt_of_lt_of_le a2 a1
          have hm'N : m' ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hmN)
          have hcop' : ∀ d, Prime d → d ∣ m' → ¬ d ∣ n := fun d hd hdm' =>
            hcop d hd (by rw [hsp]; exact dvd_mul_l hdm' _)
          have ih := hecke_mult_aux c l a heig h1 N m' n hm'N hm'0 hcop'
          have heq := heig q hqP
          obtain ⟨s1, hs1⟩ := LibHeckeOp.md_ne_of_not_dvd hq0 hqr
          obtain ⟨s2, hs2⟩ := LibHeckeOp.md_ne_of_not_dvd hq0 (LibHeckeOp.nd_mul hqP.2 hqr hqn)
          have e1 := mult_pow K hq1 (c q) (l q) a heq h1 hs1 (w + 1)
          have e2 := mult_pow K hq1 (c q) (l q) a heq h1 hs2 (w + 1)
          rw [pp_pow] at e1 e2
          rw [hsp, show q ^ (w + 1) * m' * n = q ^ (w + 1) * (m' * n) by lib_nat, e2, ih, e1]
          lib_ring

theorem hecke_mult (c l : Nat → R) (a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n)) (h1 : a 1 = K.one)
    {m n : Nat} (hm : 0 < m) (hcop : ∀ q, Prime q → q ∣ m → ¬ q ∣ n) : a (m * n) = K.mul (a m) (a n) :=
  hecke_mult_aux K c l a heig h1 m m n (Nat.le_refl m) hm hcop

end LibHeckeMult

#print axioms LibHeckeMult.hecke_mult

#print axioms LibHeckeMult.pp_pow
#print axioms LibHeckeMult.pow_pos'
#print axioms LibHeckeMult.dvd_trans'
#print axioms LibHeckeMult.dvd_mul_l
#print axioms LibHeckeMult.hecke_mult_aux
