/-
  lib/NormPhi.lean — T46 shared library (G1622): norms in ℤ[ζ_ℓ] = ℤ[x]/(Φ_ℓ) (ℓ = n + 2, n ≥ 1), via LibQNorm.

    nP A           N(A) = det M_A ∈ ℤ;   nP_mul, nP_c (N(c) = c^(ℓ−1)), nP_one
    int_unit       x·y = 1 in ℤ ⇒ x = 1 ∨ x = −1
    nP_unit        A·B = 1 ⇒ N(A) = ±1
    nP_t_pow       N(t)^ℓ = 1
    int_pow_odd    x^(2j+1) = 1 in ℤ ⇒ x = 1
    nP_t           ℓ odd ⇒ N(t) = 1;   nP_tpow  N(t^a) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QNorm

namespace LibNormPhi
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibPhiProj LibQNorm

/-- the norm ℤ[ζ_ℓ] → ℤ -/
def nP (n : Nat) (A : TP Int n) : Int := normQ LibInt.intR n (phig n) (phig_supp n) A

theorem nP_mul (n : Nat) (hn : 1 ≤ n) (A B : TP Int n) : nP n ((phiR n).mul A B) = LibInt.intR.mul (nP n A) (nP n B) :=
  norm_mul LibInt.intR n (phig n) (phig_supp n) hn A B

theorem nP_c (n : Nat) (hn : 1 ≤ n) (c : Int) : nP n (mono LibInt.intR n 0 c) = pw LibInt.intR c (n + 1) :=
  norm_c LibInt.intR n (phig n) (phig_supp n) hn c

theorem nP_one (n : Nat) (hn : 1 ≤ n) : nP n (phiR n).one = 1 := norm_one LibInt.intR n (phig n) (phig_supp n) hn

theorem two_le_mul {m k : Nat} (hm : 2 ≤ m) (hk : 1 ≤ k) : 2 ≤ m * k :=
  Nat.le_trans hm (Nat.le_mul_of_pos_right m hk)

/-- **Units of ℤ.** -/
theorem int_unit : ∀ x y : Int, LibInt.intR.mul x y = 1 → x = 1 ∨ x = -1
  | .ofNat m, .ofNat k, h => by
    have e : m * k = 1 := Int.ofNat.inj h
    cases m with
    | zero => rw [Nat.zero_mul] at e; exact Nat.noConfusion e
    | succ m =>
      cases m with
      | zero => exact Or.inl rfl
      | succ m =>
        cases k with
        | zero => rw [Nat.mul_zero] at e; exact Nat.noConfusion e
        | succ k =>
          exact absurd (two_le_mul (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) (Nat.succ_le_succ (Nat.zero_le k)))
            (by rw [e]; exact Nat.not_succ_le_self 1)
  | .ofNat m, .negSucc k, h => by
    cases m with
    | zero =>
      have e : LibInt.intR.mul (Int.ofNat 0) (Int.negSucc k) = Int.negOfNat (0 * (k + 1)) := rfl
      rw [e, Nat.zero_mul] at h
      exact Nat.noConfusion (Int.ofNat.inj h)
    | succ m => exact absurd h (fun e => Int.noConfusion e)
  | .negSucc m, .ofNat k, h => by
    cases k with
    | zero =>
      have e : LibInt.intR.mul (Int.negSucc m) (Int.ofNat 0) = Int.negOfNat ((m + 1) * 0) := rfl
      rw [e, Nat.mul_zero] at h
      exact Nat.noConfusion (Int.ofNat.inj h)
    | succ k => exact absurd h (fun e => Int.noConfusion e)
  | .negSucc m, .negSucc k, h => by
    have e : (m + 1) * (k + 1) = 1 := Int.ofNat.inj h
    cases m with
    | zero => exact Or.inr rfl
    | succ m =>
      exact absurd (two_le_mul (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))) (Nat.succ_le_succ (Nat.zero_le k)))
        (by rw [e]; exact Nat.not_succ_le_self 1)

/-- **Units have norm ±1.** -/
theorem nP_unit (n : Nat) (hn : 1 ≤ n) (A B : TP Int n) (h : (phiR n).mul A B = (phiR n).one) : nP n A = 1 ∨ nP n A = -1 := by
  have e := nP_mul n hn A B
  rw [h, nP_one n hn] at e
  exact int_unit _ _ e.symm

theorem nP_t_pow (n : Nat) (hn : 1 ≤ n) : pw LibInt.intR (nP n (tt LibInt.intR n)) (n + 2) = 1 := by
  have hm : ∀ k, nP n (pw (phiR n) (tt LibInt.intR n) k) = pw LibInt.intR (nP n (tt LibInt.intR n)) k := fun k => by
    induction k with
    | zero => exact nP_one n hn
    | succ k ih =>
      show nP n ((phiR n).mul (pw (phiR n) (tt LibInt.intR n) k) (tt LibInt.intR n)) = LibInt.intR.mul _ _
      rw [nP_mul n hn, ih]
  rw [← hm, t_pow_phi n hn]; exact nP_one n hn

theorem pw_nat : ∀ (m k : Nat), pw LibInt.intR (Int.ofNat m) k = Int.ofNat (m ^ k)
  | _, 0 => rfl
  | m, k + 1 => by
    show LibInt.intR.mul (pw LibInt.intR (Int.ofNat m) k) (Int.ofNat m) = Int.ofNat (m ^ k * m)
    rw [pw_nat m k]; rfl

theorem pw_neg_odd (a : Int) : ∀ j, pw LibInt.intR (LibInt.intR.neg a) (2 * j + 1) = LibInt.intR.neg (pw LibInt.intR a (2 * j + 1))
  | 0 => by show LibInt.intR.mul LibInt.intR.one (LibInt.intR.neg a) = LibInt.intR.neg (LibInt.intR.mul LibInt.intR.one a); lib_ring
  | j + 1 => by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by lib_nat]
    show LibInt.intR.mul (LibInt.intR.mul (pw LibInt.intR (LibInt.intR.neg a) (2 * j + 1)) (LibInt.intR.neg a)) (LibInt.intR.neg a)
      = LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.mul (pw LibInt.intR a (2 * j + 1)) a) a)
    rw [pw_neg_odd a j]; generalize pw LibInt.intR a (2 * j + 1) = u; lib_ring

theorem one_le_pow {m : Nat} (hm : 1 ≤ m) : ∀ k, 1 ≤ m ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by show 1 ≤ m ^ k * m; exact Nat.le_trans (one_le_pow hm k) (Nat.le_mul_of_pos_right _ hm)

/-- **x^(odd) = 1 in ℤ ⇒ x = 1.** -/
theorem int_pow_odd (j : Nat) : ∀ x : Int, pw LibInt.intR x (2 * j + 1) = 1 → x = 1
  | .ofNat m, h => by
    rw [pw_nat] at h
    have e : m ^ (2 * j + 1) = 1 := Int.ofNat.inj h
    cases m with
    | zero => rw [show (0 : Nat) ^ (2 * j + 1) = 0 ^ (2 * j) * 0 from rfl, Nat.mul_zero] at e; exact Nat.noConfusion e
    | succ m =>
      cases m with
      | zero => rfl
      | succ m =>
        have : 2 ≤ (m + 2) ^ (2 * j + 1) := by
          show 2 ≤ (m + 2) ^ (2 * j) * (m + 2)
          exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))
            (by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ (one_le_pow (Nat.succ_le_succ (Nat.zero_le _)) _))
        rw [e] at this; exact absurd this (Nat.not_succ_le_self 1)
  | .negSucc m, h => by
    have e : Int.negSucc m = LibInt.intR.neg (Int.ofNat (m + 1)) := rfl
    rw [e, pw_neg_odd, pw_nat] at h
    exact absurd h (fun e2 => by
      have : LibInt.intR.neg (Int.ofNat ((m + 1) ^ (2 * j + 1))) = Int.negSucc ((m + 1) ^ (2 * j + 1) - 1) := by
        obtain ⟨q, hq⟩ : ∃ q, (m + 1) ^ (2 * j + 1) = q + 1 :=
          match (m + 1) ^ (2 * j + 1), one_le_pow (Nat.succ_le_succ (Nat.zero_le m)) (2 * j + 1) with
          | q + 1, _ => ⟨q, rfl⟩
        rw [hq]; rfl
      rw [this] at e2; exact Int.noConfusion e2)

/-- **N(ζ) = 1 for odd ℓ.** -/
theorem nP_t (j : Nat) : nP (2 * j + 1) (tt LibInt.intR (2 * j + 1)) = 1 :=
  int_pow_odd (j + 1) _ (by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by lib_nat]
    exact nP_t_pow (2 * j + 1) (Nat.succ_le_succ (Nat.zero_le _)))

end LibNormPhi

#print axioms LibNormPhi.int_unit
#print axioms LibNormPhi.nP_unit
#print axioms LibNormPhi.nP_t_pow
#print axioms LibNormPhi.int_pow_odd
#print axioms LibNormPhi.nP_t

#print axioms LibNormPhi.nP_mul
#print axioms LibNormPhi.nP_c
#print axioms LibNormPhi.nP_one
#print axioms LibNormPhi.two_le_mul
#print axioms LibNormPhi.pw_nat
#print axioms LibNormPhi.pw_neg_odd
#print axioms LibNormPhi.one_le_pow
