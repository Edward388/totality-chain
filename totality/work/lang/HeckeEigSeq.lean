/-
  lang/HeckeEigSeq — T51 (tool for G4 (b2)), cycle 800: **T_p-eigen sequences are multiplicative and satisfy the Euler recursion**.
  For a coefficient sequence a : ℕ → ℤ with a(1) = 1, the eigen-equation T_p a = a(p)·a of the weight-2 Hecke operator
  T_p = U_p + w V_p reads, coefficientwise,
    (h1)  a(p·N) = a(p) a(N)                         for p ∤ N,
    (h2)  a(p·(p·n)) = a(p) a(p·n) − w a(n)           for every n.
  From these (no primality used in the algebra):
    rec_of      a(p^(k+2)) = a(p) a(p^(k+1)) − w a(p^k)
    mul_of      a(p^(k+1)·N) = a(p^(k+1)) a(N)   whenever a(p·N) = a(p) a(N)
    eigen_uniq  two sequences that are T_p-eigen at every prime p (same weight w) with equal a(p) are equal (HeckeUniq.uniq)
  So the q-series identity of G4 (b2) reduces to: both sides are T_p-eigen sequences, and their a(p) agree.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.HeckeUniq

namespace HeckeEigSeq

open FTAChain Frobenius

theorem pw1 (P : Nat) : P ^ 1 = P := by show 1 * P = P; exact (nmul_comm 1 P).trans (nmul_one _)

theorem pw2 (P k : Nat) : P ^ (k + 2) = P * (P * P ^ k) := by
  show P ^ k * P * P = P * (P * P ^ k)
  generalize P ^ k = Q
  lib_nat

theorem pw1' (P k : Nat) : P ^ (k + 1) = P * P ^ k := by
  show P ^ k * P = P * P ^ k
  generalize P ^ k = Q
  lib_nat

theorem rec_of (a : Nat → Int) (w : Int) (P : Nat) (h2 : ∀ n, a (P * (P * n)) = a P * a (P * n) - w * a n) (k : Nat) :
    a (P ^ (k + 2)) = a P * a (P ^ (k + 1)) - w * a (P ^ k) := by
  rw [pw2, pw1' P k]
  exact h2 (P ^ k)

theorem mul_of (a : Nat → Int) (w : Int) (P : Nat) (ha1 : a 1 = 1) (h2 : ∀ n, a (P * (P * n)) = a P * a (P * n) - w * a n)
    (N : Nat) (hN : a (P * N) = a P * a N) :
    ∀ k, a (P ^ (k + 1) * N) = a (P ^ (k + 1)) * a N ∧ a (P ^ (k + 2) * N) = a (P ^ (k + 2)) * a N
  | 0 => by
    have e1 : P ^ (0 + 1) * N = P * N := by rw [pw1' P 0]; show P * 1 * N = P * N; rw [nmul_one]
    have e2 : P ^ (0 + 2) * N = P * (P * N) := by rw [pw2 P 0]; show P * (P * 1) * N = P * (P * N); rw [nmul_one]; lib_nat
    have hp2 : a (P ^ (0 + 2)) = a P * a P - w := by
      rw [pw2 P 0, show P * (P * P ^ 0) = P * (P * 1) from rfl, h2 1, nmul_one, ha1]; lib_int
    refine ⟨?_, ?_⟩
    · rw [e1, show P ^ (0 + 1) = P from pw1 P]; exact hN
    · rw [e2, h2 N, hN, hp2]; lib_int
  | k + 1 => by
    match mul_of a w P ha1 h2 N hN k with
    | ⟨e0, e1⟩ =>
      refine ⟨e1, ?_⟩
      have es : P ^ (k + 1 + 2) * N = P * (P * (P ^ (k + 1) * N)) := by
        show P ^ (k + 1) * P * P * N = _
        generalize P ^ (k + 1) = Q
        lib_nat
      have es1 : P * (P ^ (k + 1) * N) = P ^ (k + 2) * N := by
        show _ = P ^ (k + 1) * P * N
        generalize P ^ (k + 1) = Q
        lib_nat
      have hr : a (P ^ (k + 1 + 2)) = a P * a (P ^ (k + 2)) - w * a (P ^ (k + 1)) := rec_of a w P h2 (k + 1)
      rw [es, h2, es1, e1, e0, hr]
      lib_int

/-- **Eigen-uniqueness**: T_p-eigen sequences (all primes p, same weights) with equal prime coefficients are equal. -/
theorem eigen_uniq (a b w : Nat → Int) (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (h1A : ∀ l m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      a ((l + 2) * (m + 1)) = a (l + 2) * a (m + 1))
    (h1B : ∀ l m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      b ((l + 2) * (m + 1)) = b (l + 2) * b (m + 1))
    (h2A : ∀ l n, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) →
      a ((l + 2) * ((l + 2) * n)) = a (l + 2) * a ((l + 2) * n) - w (l + 2) * a n)
    (h2B : ∀ l n, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) →
      b ((l + 2) * ((l + 2) * n)) = b (l + 2) * b ((l + 2) * n) - w (l + 2) * b n)
    (hab : ∀ l, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → a (l + 2) = b (l + 2)) :
    ∀ i, a (i + 1) = b (i + 1) :=
  HeckeUniq.uniq a b w ha1 hb1
    (fun l k m hp hnd => (mul_of a (w (l + 2)) (l + 2) ha1 (h2A l · hp) (m + 1) (h1A l m hp hnd) k).1)
    (fun l k m hp hnd => (mul_of b (w (l + 2)) (l + 2) hb1 (h2B l · hp) (m + 1) (h1B l m hp hnd) k).1)
    (fun l k hp => rec_of a (w (l + 2)) (l + 2) (h2A l · hp) k)
    (fun l k hp => rec_of b (w (l + 2)) (l + 2) (h2B l · hp) k)
    hab

end HeckeEigSeq

#print axioms HeckeEigSeq.pw1
#print axioms HeckeEigSeq.pw2
#print axioms HeckeEigSeq.pw1'
#print axioms HeckeEigSeq.rec_of
#print axioms HeckeEigSeq.mul_of
#print axioms HeckeEigSeq.eigen_uniq
