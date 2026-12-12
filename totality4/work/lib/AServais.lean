/-
  lib/AServais.lean — T46 shared library (Servais: the smallest prime factor of a perfect number is at most ω(n)):
    tele          increasing primes p_i = P_i + 1 with P_1 ≥ P ≥ 1, k of them:  pp · P ≤ qq · (P + k)
                  (prod p_i/(p_i - 1) ≤ (P + k)/P, telescoping over P, P + 1, ..., P + k)
    servais       σ(n) = 2n, n = prod p_i^(a_i) with increasing primes  ⇒  p_1 ≤ k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectNo3

namespace LibAServais
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3

/-- **Telescoping bound for prod p/(p-1).** -/
theorem tele : ∀ (L : List (Nat × Nat)) (P : Nat), 1 ≤ P → chainP L → headGe P L →
    pp L * P ≤ qq L * (P + L.length)
  | [], P, _, _, _ => by show 1 * P ≤ 1 * (P + 0); rw [Nat.add_zero]; exact Nat.le_refl _
  | x :: L, P, hP, hc, hh => by
    have hx : P ≤ x.1 := hh
    have hx1 : 1 ≤ x.1 := Nat.le_trans hP hx
    have ih : pp L * (x.1 + 1) ≤ qq L * (x.1 + 1 + L.length) := by
      cases L with
      | nil => exact tele [] (x.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) trivial trivial
      | cons y L => exact tele (y :: L) (x.1 + 1) (Nat.succ_le_succ (Nat.zero_le _)) hc.2 (show x.1 + 1 ≤ y.1 from hc.1)
    -- pp (x :: L) * x.1 ≤ qq (x :: L) * (x.1 + k)
    have h1 : pp (x :: L) * x.1 ≤ qq (x :: L) * (x.1 + (L.length + 1)) := by
      show (x.1 + 1) * pp L * x.1 ≤ x.1 * qq L * (x.1 + (L.length + 1))
      have e1 : (x.1 + 1) * pp L * x.1 = x.1 * (pp L * (x.1 + 1)) := by
        generalize x.1 = u; generalize pp L = v; lib_nat
      have e2 : x.1 * qq L * (x.1 + (L.length + 1)) = x.1 * (qq L * (x.1 + 1 + L.length)) := by
        generalize x.1 = u; generalize qq L = v; generalize L.length = w; lib_nat
      rw [e1, e2]; exact Nat.mul_le_mul_left _ ih
    -- (x + k) P ≤ (P + k) x
    have h2 : (x.1 + (L.length + 1)) * P ≤ (P + (L.length + 1)) * x.1 := by
      obtain ⟨d, hd⟩ := Nat.le.dest hx
      rw [← hd]
      exact Nat.le.intro (k := (L.length + 1) * d) (by
        generalize L.length + 1 = K; lib_nat)
    have h3 : pp (x :: L) * P * x.1 ≤ qq (x :: L) * (P + (L.length + 1)) * x.1 := by
      have a1 : pp (x :: L) * P * x.1 = pp (x :: L) * x.1 * P := by
        generalize pp (x :: L) = u; generalize x.1 = v; lib_nat
      have a2 : qq (x :: L) * (P + (L.length + 1)) * x.1 = qq (x :: L) * ((P + (L.length + 1)) * x.1) := by
        generalize qq (x :: L) = u; generalize x.1 = v; generalize L.length + 1 = w; lib_nat
      rw [a1, a2]
      exact Nat.le_trans (Nat.mul_le_mul_right P h1)
        (by
          rw [show qq (x :: L) * (x.1 + (L.length + 1)) * P = qq (x :: L) * ((x.1 + (L.length + 1)) * P) by
            generalize qq (x :: L) = u; generalize x.1 + (L.length + 1) = v; lib_nat]
          exact Nat.mul_le_mul_left _ h2)
    exact Nat.le_of_mul_le_mul_right h3 hx1

/-- **Servais' theorem**: the smallest prime factor of a perfect number is at most the number of prime factors. -/
theorem servais (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (h : LibDivFun.sig intR 1 (nval (x :: L)) = 2 * ((nval (x :: L) : Nat) : Int)) : x.1 + 1 ≤ (x :: L).length := by
  cases Nat.lt_or_ge x.1 (x :: L).length with
  | inl hl => exact hl
  | inr hge =>
    have hx1 : 1 ≤ x.1 := Nat.le_of_lt_succ hp.1.1
    have ht := tele (x :: L) x.1 hx1 hc (Nat.le_refl _)
    have hb : pp (x :: L) ≤ 2 * qq (x :: L) := by
      apply Nat.le_of_mul_le_mul_right (c := x.1) _ hx1
      apply Nat.le_trans ht
      rw [show 2 * qq (x :: L) * x.1 = qq (x :: L) * (x.1 + x.1) by generalize qq (x :: L) = u; generalize x.1 = v; lib_nat]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hge _)
    exact absurd h (not_perfect_list x L hp (chain_distinct _ hc) hb)

end LibAServais

#print axioms LibAServais.tele
#print axioms LibAServais.servais
