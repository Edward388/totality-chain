/-
  lib/HeckeUnique.lean — T46 shared library (G1449, agent1 T51): eigenvalues determine a normalized simultaneous eigenvector.

  a, b : Nat → R both with a_1 = b_1 = 1 and, for every prime q, T_q a = λ_q a, T_q b = λ_q b (LibHeckeOp.hk, same weight factors c_q):
    pow_eq        a(q^r) = b(q^r) for every r          (eig_one, eig_pow)
    hecke_unique  a n = b n for every n > 0             (HeckeMult.hecke_mult and strong induction on n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeMult

namespace LibHeckeUnique
open DetChain LibRing LibMod LibHeckeOp LibHeckeEigen LibHeckeMultPow LibHeckeMult LibPrimePow LibVal

variable {R : Type} (K : CRing R)

theorem pow_eq {p : Nat} (hp1 : 1 < p) (c l : R) (a b : Nat → R)
    (ha : ∀ n, hk K p c a n = K.mul l (a n)) (hb : ∀ n, hk K p c b n = K.mul l (b n))
    (ha1 : a 1 = K.one) (hb1 : b 1 = K.one) : ∀ r, a (pp p r) = b (pp p r) ∧ a (pp p (r + 1)) = b (pp p (r + 1))
  | 0 => by
    refine ⟨by show a 1 = b 1; rw [ha1, hb1], ?_⟩
    rw [show pp p 1 = p * 1 from rfl, show p * 1 = p by lib_nat, eig_one K hp1 c l a ha ha1, eig_one K hp1 c l b hb hb1]
  | r + 1 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
    obtain ⟨i0, i1⟩ := pow_eq hp1 c l a b ha hb ha1 hb1 r
    refine ⟨i1, ?_⟩
    rw [eig_pow K hp0 c l a ha r, eig_pow K hp0 c l b hb r, i0, i1]

theorem unique_aux (c l : Nat → R) (a b : Nat → R)
    (ha : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n))
    (hb : ∀ q, Prime q → ∀ n, hk K q (c q) b n = K.mul (l q) (b n))
    (ha1 : a 1 = K.one) (hb1 : b 1 = K.one) : ∀ N m, m ≤ N → 0 < m → a m = b m
  | 0, m, hmN, hm => absurd (Nat.lt_of_lt_of_le hm hmN) (Nat.lt_irrefl 0)
  | N + 1, m, hmN, hm => by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m0 =>
      cases m0 with
      | zero => show a 1 = b 1; rw [ha1, hb1]
      | succ m1 =>
        have hm2 : 2 ≤ m1 + 1 + 1 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m1))
        obtain ⟨q, hqP, hqm⟩ := exists_prime_dvd (m1 + 1 + 1) (m1 + 1 + 1) (Nat.le_refl _) hm2
        have hq1 : 1 < q := hqP.1
        have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq1
        obtain ⟨hsp, hqr⟩ := vp_spec hq1 hm
        generalize vp q (m1 + 1 + 1) = v at hsp
        generalize vpRest q (m1 + 1 + 1) = m' at hsp hqr
        cases v with
        | zero =>
          rw [show q ^ 0 * m' = m' by show 1 * m' = m'; lib_nat] at hsp
          rw [hsp] at hqm
          exact absurd hqm hqr
        | succ w =>
          have hm'0 : 0 < m' := by
            cases m' with
            | zero => rw [show q ^ (w + 1) * 0 = 0 by lib_nat] at hsp; exact absurd hsp (fun h => Nat.noConfusion h)
            | succ k => exact Nat.zero_lt_succ k
          have h2 : 2 ≤ q ^ (w + 1) := by
            show 2 ≤ q ^ w * q
            exact Nat.mul_le_mul (pow_pos' hq0 w) hq1
          have hlt : m' < m1 + 1 + 1 := by
            rw [hsp]
            have a1 : 2 * m' ≤ q ^ (w + 1) * m' := Nat.mul_le_mul_right m' h2
            have a2 : m' < 2 * m' := by
              rw [show 2 * m' = m' + m' by lib_nat]
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m') (Nat.add_le_add_left hm'0 m')
            exact Nat.lt_of_lt_of_le a2 a1
          have hm'N : m' ≤ N := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hmN)
          have ih := unique_aux c l a b ha hb ha1 hb1 N m' hm'N hm'0
          have hcop : ∀ d, Prime d → d ∣ q ^ (w + 1) → ¬ d ∣ m' := fun d hd hdq hdm => by
            have e1 := cop_pow hqP hqr (w + 1) d hdq hdm
            rw [e1] at hd; exact Nat.lt_irrefl 1 hd.1
          have ea := hecke_mult K c l a ha ha1 (pow_pos' hq0 (w + 1)) hcop
          have eb := hecke_mult K c l b hb hb1 (pow_pos' hq0 (w + 1)) hcop
          have pe := (pow_eq K hq1 (c q) (l q) a b (ha q hqP) (hb q hqP) ha1 hb1 (w + 1)).1
          rw [pp_pow] at pe
          rw [hsp, ea, eb, pe, ih]

theorem hecke_unique (c l : Nat → R) (a b : Nat → R)
    (ha : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n))
    (hb : ∀ q, Prime q → ∀ n, hk K q (c q) b n = K.mul (l q) (b n))
    (ha1 : a 1 = K.one) (hb1 : b 1 = K.one) {n : Nat} (hn : 0 < n) : a n = b n :=
  unique_aux K c l a b ha hb ha1 hb1 n n (Nat.le_refl n) hn

end LibHeckeUnique

#print axioms LibHeckeUnique.pow_eq
#print axioms LibHeckeUnique.hecke_unique

#print axioms LibHeckeUnique.unique_aux
