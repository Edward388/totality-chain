/-
  lib/acc/AccAmpR.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification in NP form on a power-of-two table
  length. encAR K R t y = encR K R (t+1) (bits of y as coefficients) has length 2·h, h = R·2^t (a power of two when
  R is). For h = c·d and 2·n·c² ≤ R, every word fw of length 2h agreeing with encAR y in at least h + d places
  (a 1/2 + 1/(2c) fraction) admits advice positions A with (|A|+1)·n ≤ R such that every n-bit z with the same
  agreement and the same bits on A equals y (amp_r).
    encAR, len_encAR, encAR_pair, amp_r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncR

namespace LibAccAmpR
open LibAccNWGen LibAccConcatPos LibAccJohnson1 LibAccJohnson2 LibAccAdvice LibAccEncW LibAccAmpNP LibAccAmpBound LibAccEncR
open LibZp LibEulerCrit

def encAR (K R t : Nat) (y : List Bool) : List Bool := encR K R (t + 1) (mpN bitv y)

theorem len_encAR (K R t : Nat) (y : List Bool) : (encAR K R t y).length = 2 * (R * 2 ^ t) := by
  show (encR K R (t + 1) (mpN bitv y)).length = _
  rw [len_encR]
  show R * (2 ^ t * 2) = _
  generalize 2 ^ t = c; lib_nat

theorem encAR_pair (m : Nat) (hp : Prime1 (k m)) (hK : 2 ≤ k m + 1) (n R t : Nat) (hR : R ≤ k m + 1)
    (hT : k m + 1 ≤ 2 ^ (t + 1)) (z1 z2 : List Bool) (h1 : z1.length = n) (h2 : z2.length = n) (hne : z1 ≠ z2) :
    agr (encAR (k m) R t z1) (encAR (k m) R t z2) ≤ R * 2 ^ t + 2 ^ t * n := by
  have h := encR_ne m hp n R t hR hT (mpN bitv z1) (mpN bitv z2) ((len_mpN bitv z1).trans h1) ((len_mpN bitv z2).trans h2)
    (fun c hc => Nat.lt_of_lt_of_le (mem_mpN_bitv z1 c hc) hK) (fun c hc => Nat.lt_of_lt_of_le (mem_mpN_bitv z2 c hc) hK)
    (fun e => hne (mpN_bitv_inj z2 z1 e).symm)
  have e : 2 ^ t * (R + n) = R * 2 ^ t + 2 ^ t * n := by generalize 2 ^ t = c; lib_nat
  rw [e] at h
  exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_succ _))

/-- **AmpNP on a power-of-two table length, concrete parameters.** -/
theorem amp_r (m : Nat) (hp : Prime1 (k m)) (hK : 2 ≤ k m + 1) (n R t c d : Nat) (hR : R ≤ k m + 1)
    (hT : k m + 1 ≤ 2 ^ (t + 1)) (hcd : R * 2 ^ t = c * d) (hc : 1 ≤ c) (hRn : 2 * n * (c * c) ≤ R)
    (fw y : List Bool) (hfw : fw.length = 2 * (R * 2 ^ t)) (hy : y.length = n)
    (hya : R * 2 ^ t + d ≤ agr (encAR (k m) R t y) fw) :
    ∃ A : List Nat, (A.length + 1) * n ≤ R ∧
      ∀ z, z.length = n → R * 2 ^ t + d ≤ agr (encAR (k m) R t z) fw → agreeOn A y z = true → z = y := by
  have hT1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have ha : fw.length ≤ 2 * (R * 2 ^ t + d) := by
    rw [hfw]; exact Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_add_right _ _)
  match amp_unique (encAR (k m) R t) n (R * 2 ^ t + d) (R * 2 ^ t + 2 ^ t * n) fw y
    (fun z _ => (len_encAR _ R t z).trans hfw.symm)
    (fun z1 z2 h1 h2 hne => encAR_pair m hp hK n R t hR hT z1 z2 h1 h2 hne) ha hy hya with
  | ⟨A, L, hAL, hj, hu⟩ =>
    refine ⟨A, ?_, hu⟩
    rw [hfw] at hj
    have hD : 2 ^ t * n * (R * 2 ^ t) + 2 ^ t * n * (R * 2 ^ t) ≤ d * d := by
      refine cancel_mul (c * c) _ _ (Nat.mul_le_mul hc hc) ?_
      have e1 : c * c * (2 ^ t * n * (R * 2 ^ t) + 2 ^ t * n * (R * 2 ^ t)) = (2 * n * (c * c)) * (2 ^ t * (R * 2 ^ t)) := by
        generalize 2 ^ t = T; lib_nat
      have e2 : c * c * (d * d) = R * (2 ^ t * (R * 2 ^ t)) := by
        have e3 : c * c * (d * d) = (c * d) * (c * d) := by lib_nat
        rw [e3, ← hcd]
        generalize 2 ^ t = T; lib_nat
      rw [e1, e2]
      exact Nat.mul_le_mul hRn (Nat.le_refl _)
    have hl := list_bound L (R * 2 ^ t) d (2 ^ t * n) (2 ^ t * n * (R * 2 ^ t)) hj hD
    have hA := Nat.le_trans (Nat.mul_le_mul hAL (Nat.le_refl (2 ^ t * n * (R * 2 ^ t)))) hl
    match Nat.decLe 1 R with
    | isFalse h0 =>
      have hR0 : R = 0 := match R, h0 with
        | 0, _ => rfl
        | _ + 1, h0 => absurd (Nat.succ_le_succ (Nat.zero_le _)) h0
      rw [hR0] at hRn
      have hn0 : 2 * n * (c * c) = 0 := match 2 * n * (c * c), hRn with
        | 0, _ => rfl
        | _ + 1, h => absurd h (Nat.not_succ_le_zero _)
      have : n = 0 := by
        match n, hn0 with
        | 0, _ => rfl
        | n' + 1, h =>
          have e : 2 * (n' + 1) * (c * c) = (c * c) + (2 * n' + 1) * (c * c) := by lib_nat
          rw [e] at h
          have hcc : 1 ≤ c * c := Nat.mul_le_mul hc hc
          have : 1 ≤ 0 := h ▸ Nat.le_trans hcc (Nat.le_add_right _ _)
          exact absurd this (Nat.not_succ_le_zero 0)
      rw [this, hR0]; exact Nat.le_refl _
    | isTrue h1 =>
      refine cancel_mul (2 ^ t * (R * 2 ^ t)) _ _ (Nat.mul_le_mul hT1 (Nat.mul_le_mul h1 hT1)) ?_
      have e4 : 2 ^ t * (R * 2 ^ t) * ((A.length + 1) * n) = (A.length + 1) * (2 ^ t * n * (R * 2 ^ t)) := by
        generalize 2 ^ t = T; generalize A.length = l; lib_nat
      have e5 : 2 ^ t * (R * 2 ^ t) * R = (R * 2 ^ t) * (R * 2 ^ t) := by generalize 2 ^ t = T; lib_nat
      rw [e4, e5]
      exact hA

end LibAccAmpR

#print axioms LibAccAmpR.len_encAR
#print axioms LibAccAmpR.encAR_pair
#print axioms LibAccAmpR.amp_r
