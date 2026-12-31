/-
  lib/MersExp.lean — T46 shared library, cycle 722 (G609, G611): Mersenne exponents.

    geo, geo_pow   (b+1)^e = 1 + b·G(e)   (subtraction-free geometric sum)
    npow_mul       q^{ab} = (q^a)^b
    pow2_lt        d < n ⇒ 2^d < 2^n
    mers_exp       M + 1 = 2^n, M prime (divisors 1, M), 2 ≤ n ⇒ n prime
    base_two       M + 1 = (b+2)^{n+2}, M prime ⇒ b = 0 (the base is 2)
  Lean 4 core only, no axioms.
-/
import lib.ProthIff
import lib.PockCore

namespace LibMersExp

def geo (b : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => 1 + (b + 1) * geo b e

theorem geo_pow (b : Nat) : ∀ e, (b + 1) ^ e = 1 + b * geo b e
  | 0 => rfl
  | e + 1 => by
    show (b + 1) ^ e * (b + 1) = 1 + b * (1 + (b + 1) * geo b e)
    rw [geo_pow b e]; generalize geo b e = g; lib_nat

theorem npow_mul (q a : Nat) : ∀ b, q ^ (a * b) = (q ^ a) ^ b
  | 0 => rfl
  | b + 1 => by
    show q ^ (a * b + a) = (q ^ a) ^ b * q ^ a
    rw [LibPockCore.npow_add, npow_mul q a b]

theorem pow2_lt (d : Nat) : ∀ c, 2 ^ d < 2 ^ (d + c + 1)
  | 0 => by
    show 2 ^ d < 2 ^ d * 2
    have := LibProth.pow2_pos d
    rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right this
  | c + 1 => by
    show 2 ^ d < 2 ^ (d + c + 1) * 2
    have := pow2_lt d c
    rw [Nat.mul_two]; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

/-- **Mersenne exponent:** 2^n − 1 prime ⇒ n prime. -/
theorem mers_exp (n M : Nat) (hM : M + 1 = 2 ^ n) (hn : 2 ≤ n) (hp : ∀ d, d ∣ M → d = 1 ∨ d = M) :
    ∀ d, d ∣ n → d = 1 ∨ d = n := by
  intro d ⟨e, he⟩
  cases Nat.decEq d 1 with
  | isTrue h => exact Or.inl h
  | isFalse hd1 =>
  cases Nat.decEq d n with
  | isTrue h => exact Or.inr h
  | isFalse hdn =>
  exfalso
  -- d ≥ 2
  have hd0 : d ≠ 0 := fun h => by rw [h, Nat.zero_mul] at he; rw [he] at hn; exact absurd hn (by decide)
  have hd2 : 2 ≤ d := by
    cases d with
    | zero => exact absurd rfl hd0
    | succ d => cases d with
      | zero => exact absurd rfl hd1
      | succ d => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))
  -- D = 2^d − 1, D + 1 = 2^d, D ∣ M
  obtain ⟨D, hD⟩ := LibNatSub.le_ex (LibProth.pow2_pos d)
  have hDM : M = D * geo D e := by
    have h1 : M + 1 = (D + 1) ^ e := by rw [hM, he, npow_mul, hD, Nat.add_comm]
    rw [geo_pow] at h1
    exact Nat.succ.inj (h1.trans (Nat.add_comm _ _))
  cases hp D ⟨geo D e, hDM⟩ with
  | inl h =>
    have : 2 ^ d = 2 := by rw [hD, h]
    have h4 : 2 ^ 2 ≤ 2 ^ d := by
      obtain ⟨c, hc⟩ := LibNatSub.le_ex hd2
      rw [hc]; rw [LibPockCore.npow_add]; exact Nat.le_mul_of_pos_right _ (LibProth.pow2_pos c)
    rw [this] at h4; exact absurd h4 (by decide)
  | inr h =>
    -- D = M ⇒ 2^d = 2^n ⇒ d = n
    have e2 : 2 ^ d = 2 ^ n := by rw [hD, ← hM, h, Nat.add_comm]
    cases Nat.lt_or_ge d n with
    | inl hlt =>
      obtain ⟨c, hc⟩ := LibNatSub.le_ex hlt
      have := pow2_lt d c
      rw [show d + c + 1 = n by rw [hc]; lib_nat, ← e2] at this
      exact Nat.lt_irrefl _ this
    | inr hge =>
      cases Nat.lt_or_ge n d with
      | inl hlt =>
        obtain ⟨c, hc⟩ := LibNatSub.le_ex hlt
        have := pow2_lt n c
        rw [show n + c + 1 = d by rw [hc]; lib_nat, e2] at this
        exact Nat.lt_irrefl _ this
      | inr hle => exact hdn (Nat.le_antisymm hle hge)

/-- **The base is 2:** (b+2)^{n+2} − 1 prime ⇒ b = 0. -/
theorem base_two (b n M : Nat) (hM : M + 1 = (b + 2) ^ (n + 2)) (hp : ∀ d, d ∣ M → d = 1 ∨ d = M) : b = 0 := by
  have hMg : M = (b + 1) * geo (b + 1) (n + 2) := by
    have h1 := geo_pow (b + 1) (n + 2)
    rw [show b + 1 + 1 = b + 2 from rfl, ← hM] at h1
    exact Nat.succ.inj (h1.trans (Nat.add_comm _ _))
  cases hp (b + 1) ⟨_, hMg⟩ with
  | inl h => exact Nat.succ.inj h
  | inr h =>
    exfalso
    -- b + 1 = M = (b+1)·geo ⇒ geo = 1, but geo (n+2) ≥ 2
    have hg : 2 ≤ geo (b + 1) (n + 2) := by
      show 2 ≤ 1 + (b + 2) * (1 + (b + 2) * geo (b + 1) n)
      have h1 : 1 ≤ (b + 2) * (1 + (b + 2) * geo (b + 1) n) := by
        rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (b + 1))) (Nat.le_add_right _ _)
      exact Nat.add_le_add_left h1 1
    have : (b + 1) * 2 ≤ (b + 1) * geo (b + 1) (n + 2) := Nat.mul_le_mul_left _ hg
    rw [← hMg, ← h, Nat.mul_two] at this
    exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos b) _) this)

end LibMersExp

#print axioms LibMersExp.mers_exp
#print axioms LibMersExp.base_two

#print axioms LibMersExp.geo_pow
#print axioms LibMersExp.npow_mul
#print axioms LibMersExp.pow2_lt
