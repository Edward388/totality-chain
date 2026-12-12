/-
  lib/HeckeTrunc.lean — T46 shared library (G1453, agent1 T51): Hecke operators on truncated q-expansions.

    dv_le       n / p ≤ n  (p > 0, LibMod.dv)
    hk_agree    a, b agree on indices ≤ p·N ⇒ T_p a, T_p b agree on indices ≤ N
    hk2_agree   a, b agree on indices ≤ q·(p·N) ⇒ T_q T_p a, T_q T_p b agree on indices ≤ N
    eig_trunc   if b agrees with a T_p-eigenvector a on indices ≤ p·N, then T_p b = λ·b on indices ≤ N
  So finitely many coefficients determine the Hecke images up to a bound (computations with truncated series).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOp
import lib.NatLe

namespace LibHeckeTrunc
open DetChain LibRing LibMod LibHeckeOp

variable {R : Type} (K : CRing R)

theorem dv_le {p : Nat} (hp : 0 < p) (n : Nat) : dv p n ≤ n := by
  have h1 : 1 * dv p n ≤ p * dv p n := Nat.mul_le_mul_right (dv p n) hp
  rw [Nat.one_mul] at h1
  exact Nat.le_trans h1 (LibNatLe.le_of_eq_add (spec p n))

theorem hk_agree {p N : Nat} (hp : 0 < p) (c : R) (a b : Nat → R) (h : ∀ k, k ≤ p * N → a k = b k) :
    ∀ n, n ≤ N → hk K p c a n = hk K p c b n := by
  intro n hn
  have hpn : p * n ≤ p * N := Nat.mul_le_mul_left p hn
  have hN : N ≤ p * N := by
    have h1 : 1 * N ≤ p * N := Nat.mul_le_mul_right N hp
    rw [Nat.one_mul] at h1; exact h1
  have hd : dv p n ≤ p * N := Nat.le_trans (Nat.le_trans (dv_le hp n) hn) hN
  unfold hk
  rw [h (p * n) hpn, h (dv p n) hd]

theorem hk2_agree {p q N : Nat} (hp : 0 < p) (hq : 0 < q) (cp cq : R) (a b : Nat → R)
    (h : ∀ k, k ≤ q * (p * N) → a k = b k) :
    ∀ n, n ≤ N → hk K q cq (hk K p cp a) n = hk K q cq (hk K p cp b) n :=
  hk_agree K hq cq _ _ (hk_agree K hp cp a b (fun k hk =>
    h k (by rw [show q * (p * N) = p * (q * N) by lib_nat]; exact hk)))

theorem eig_trunc {p N : Nat} (hp : 0 < p) (c l : R) (a b : Nat → R)
    (heig : ∀ n, hk K p c a n = K.mul l (a n)) (h : ∀ k, k ≤ p * N → a k = b k) :
    ∀ n, n ≤ N → hk K p c b n = K.mul l (b n) := by
  intro n hn
  have hN : n ≤ p * N := by
    have h1 : 1 * N ≤ p * N := Nat.mul_le_mul_right N hp
    rw [Nat.one_mul] at h1; exact Nat.le_trans hn h1
  rw [← hk_agree K hp c a b h n hn, heig n, h n hN]

end LibHeckeTrunc

#print axioms LibHeckeTrunc.dv_le
#print axioms LibHeckeTrunc.hk_agree
#print axioms LibHeckeTrunc.hk2_agree
#print axioms LibHeckeTrunc.eig_trunc
