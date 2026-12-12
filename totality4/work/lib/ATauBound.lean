/-
  lib/ATauBound.lean — T46 shared library (G2644, for agent1 / agent2 (polynomial size of coefficients)):
    succ_le_pow     2 ≤ p ⇒ k + 1 ≤ p^k
    tau_le          τ(n) ≤ n  for n > 0           (multiplicative domination by the identity)
    pow_pow'        (a^b)^c = a^(b c)
    poly_bound      |h(n)|² ≤ (τ(n)^R)² n^w  ⇒  |h(n)|² ≤ n^(2R + w)
    ram_poly7, ram_poly163    CM newforms: |aZ(n)|² ≤ n³
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AConvRam

namespace LibATauBound
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibARamanujan LibARamGlobal LibARamGen LibAConvRam LibAMult LibAHeckeRel LibARat

theorem succ_le_pow {p : Nat} (hp : 2 ≤ p) : ∀ k, k + 1 ≤ p ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := succ_le_pow hp k
    show k + 1 + 1 ≤ p ^ k * p
    have h1 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
    have h2 : k + 1 + 1 ≤ p ^ k * 2 := by
      have h3 : 1 ≤ p ^ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) ih
      have h4 := Nat.add_le_add ih h3
      rw [show p ^ k * 2 = p ^ k + p ^ k by lib_nat]; exact h4
    exact Nat.le_trans h2 h1

/-- **Divisor bound τ(n) ≤ n.** -/
theorem tau_le : ∀ n, 0 < n → (tau n).natAbs ≤ n := fun n hn0 =>
  mult_dom (fun n => (tau n).natAbs) (fun n => n)
    (fun a b ha hb hc => by
      show (tau (a * b)).natAbs = (tau a).natAbs * (tau b).natAbs
      rw [tau_mult a b ha hb hc]; exact natAbs_mul _ _)
    (fun _ _ _ _ _ => rfl)
    (by have h := tau_pow LibMultUnique.prime2 0; show (tau 1).natAbs ≤ 1; rw [h]; exact Nat.le_refl 1)
    (fun p k hpP => by
      show (tau (p ^ (k + 1))).natAbs ≤ p ^ (k + 1)
      rw [tau_pow hpP]
      exact succ_le_pow hpP.1 (k + 1)) n n (Nat.le_refl n) hn0

theorem pow_pow' (a b : Nat) : ∀ c, (a ^ b) ^ c = a ^ (b * c)
  | 0 => rfl
  | c + 1 => by
    show (a ^ b) ^ c * a ^ b = a ^ (b * (c + 1))
    rw [pow_pow' a b c, show b * (c + 1) = b * c + b by lib_nat, LibASym3Ram.pw_add]

theorem poly_bound (A : Nat) (n R w : Nat) (hn : 0 < n) (h : A ≤ (tau n).natAbs ^ R * (tau n).natAbs ^ R * n ^ w) :
    A ≤ n ^ (2 * R + w) := by
  have ht := pow_le_pow_l (tau_le n hn) R
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ht ht)) (Nat.le_of_eq ?_))
  rw [show 2 * R + w = R + R + w by lib_nat, LibASym3Ram.pw_add, LibASym3Ram.pw_add]

theorem ram_poly7 : ∀ n, 0 < n → (aZ 0 6 n).natAbs * (aZ 0 6 n).natAbs ≤ n ^ 3 := fun n hn => by
  have h := ram_all7 n hn
  have e : (tau n).natAbs * (tau n).natAbs * n = (tau n).natAbs ^ 1 * (tau n).natAbs ^ 1 * n ^ 1 := by
    show _ = 1 * (tau n).natAbs * (1 * (tau n).natAbs) * (1 * n); lib_nat
  rw [e] at h
  exact poly_bound _ n 1 1 hn h

theorem ram_poly163 : ∀ n, 0 < n → (aZ 39 162 n).natAbs * (aZ 39 162 n).natAbs ≤ n ^ 3 := fun n hn => by
  have h := ram_all163 n hn
  have e : (tau n).natAbs * (tau n).natAbs * n = (tau n).natAbs ^ 1 * (tau n).natAbs ^ 1 * n ^ 1 := by
    show _ = 1 * (tau n).natAbs * (1 * (tau n).natAbs) * (1 * n); lib_nat
  rw [e] at h
  exact poly_bound _ n 1 1 hn h

end LibATauBound

#print axioms LibATauBound.succ_le_pow
#print axioms LibATauBound.tau_le
#print axioms LibATauBound.pow_pow'
#print axioms LibATauBound.poly_bound
#print axioms LibATauBound.ram_poly7
#print axioms LibATauBound.ram_poly163
