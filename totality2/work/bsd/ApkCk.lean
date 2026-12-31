/-
  bsd/ApkCk.lean — BSD goal BB-1q-5b-2 (the prime-power coefficients of the fixed statement at E32): the
  discriminant of y^2 = x^3 - x is 64, so every odd prime p is a good prime (good_odd), and then the pair
  recursion apkPair of the fixed statement (stmt/bsdf/Curve) is the Euler-factor recursion ck of bsd/LocalCoef:
      apkPair e32 p (n + 1) = (c_{n+1}, c_n),   (apkPair e32 p k).1 = c_k,   c = ck (a_p) p
  (apk_ck, apk_fst). With bsd/LocalCoef.split_local and inert_local this identifies a_{p^k}(E32) with the local
  coefficients of the Hecke character psi at every odd prime.
    disc_e32, not_dvd_64, good_odd, apk_ck, apk_fst
  Lean 4 core plus bsd/LocalCoef, bsd/MinFacP, lib/Gcd. Proofs by hand.
-/
import bsd.LocalCoef
import bsd.MinFacP
import lib.Gcd

namespace ApkCk
open Open.BSDF BB1Stmt LocalCoef

theorem disc_e32 : disc e32 = 64 := rfl

theorem dvd2 {p : Nat} (hp : LibPrimePow.Prime p) (m : Nat) (h : p ∣ 2 * m) : p ∣ 2 ∨ p ∣ m :=
  LibGcd.euclid_prime hp.2 h

/-- **An odd prime does not divide 64.** -/
theorem not_dvd_64 {p : Nat} (hp : LibPrimePow.Prime p) (h2 : p ≠ 2) : ¬ p ∣ 64 := by
  intro h
  have two : p ∣ 2 → False := fun hd =>
    h2 (Nat.le_antisymm (MinFacP.le_of_dvd' (Nat.lt_succ_of_lt (Nat.lt_succ_self 0)) hd) hp.1)
  have one : p ∣ 1 → False := fun hd =>
    absurd (Nat.lt_of_lt_of_le hp.1 (MinFacP.le_of_dvd' (Nat.lt_succ_self 0) hd)) (Nat.lt_irrefl 1)
  cases dvd2 hp 32 h with
  | inl a => exact two a
  | inr h =>
    cases dvd2 hp 16 h with
    | inl a => exact two a
    | inr h =>
      cases dvd2 hp 8 h with
      | inl a => exact two a
      | inr h =>
        cases dvd2 hp 4 h with
        | inl a => exact two a
        | inr h =>
          cases dvd2 hp 2 h with
          | inl a => exact two a
          | inr h =>
            cases dvd2 hp 1 h with
            | inl a => exact two a
            | inr a => exact one a

/-- **Every odd prime is good for E32.** -/
theorem good_odd {p : Nat} (hp : LibPrimePow.Prime p) (h2 : p ≠ 2) : goodB e32 p = true := by
  have hne : ¬ (disc e32 % Int.ofNat p = 0) := by
    rw [disc_e32]
    intro h
    have h' : Int.ofNat (64 % p) = Int.ofNat 0 := h
    exact not_dvd_64 hp h2 (ModLink.dvd_of_mod p (Nat.lt_trans (Nat.lt_succ_self 0) hp.1) 64 (Int.ofNat.inj h'))
  show (!(decide (disc e32 % Int.ofNat p = 0))) = true
  rw [decide_eq_false hne]
  rfl

/-- **The pair recursion is the Euler-factor recursion.** -/
theorem apk_ck (p : Nat) (hg : goodB e32 p = true) : ∀ n : Nat,
    apkPair e32 p (n + 1) = (ck (ap e32 p) (Int.ofNat p) (n + 1), ck (ap e32 p) (Int.ofNat p) n)
  | 0 => by
    show (ap e32 p * 1 - (if goodB e32 p = true then Int.ofNat p else 0) * 0, 1) = (ap e32 p, 1)
    rw [hg]
    show (ap e32 p * 1 - Int.ofNat p * 0, 1) = (ap e32 p, 1)
    have e : ap e32 p * 1 - Int.ofNat p * 0 = ap e32 p := by lib_int
    rw [e]
  | n + 1 => by
    show (ap e32 p * (apkPair e32 p (n + 1)).1 - (if goodB e32 p = true then Int.ofNat p else 0) * (apkPair e32 p (n + 1)).2,
        (apkPair e32 p (n + 1)).1)
      = (ap e32 p * ck (ap e32 p) (Int.ofNat p) (n + 1) - Int.ofNat p * ck (ap e32 p) (Int.ofNat p) n,
        ck (ap e32 p) (Int.ofNat p) (n + 1))
    rw [apk_ck p hg n, hg]
    rfl

/-- **a_{p^k} of the fixed statement is c_k.** -/
theorem apk_fst (p : Nat) (hg : goodB e32 p = true) : ∀ k : Nat,
    (apkPair e32 p k).1 = ck (ap e32 p) (Int.ofNat p) k
  | 0 => rfl
  | n + 1 => by rw [apk_ck p hg n]

end ApkCk

#print axioms ApkCk.disc_e32
#print axioms ApkCk.dvd2
#print axioms ApkCk.not_dvd_64
#print axioms ApkCk.good_odd
#print axioms ApkCk.apk_ck
#print axioms ApkCk.apk_fst
