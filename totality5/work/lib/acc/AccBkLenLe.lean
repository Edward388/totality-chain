/-
  lib/acc/AccBkLenLe.lean — T46 shared library, P vs NP cell 5' (round 979, W66deg D7). **W66deg at input length N.**
  len_le: the bit-k template has length at most (n + 1)(k + 2)(130 W + 164) (from AccBkLen.len_tBk, term by term).
  sig3_xor_bkN: an XOR of MOD_6 gates (weights below 6) deciding Sig3Lang at length N = |tBk k W n|, 2^k = e + 2,
  n + 2k + 4 <= 2^W, m (e + 2) <= n, has m^(e+2) <= 2 Kc (e+1) W_c while N <= (n+1)(k+2)(130 W + 164).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBkLen
namespace LibAccBkLenLe
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6G (getB)

theorem le_split (W : Nat) (c : Nat) (A : Nat) (h : 130 * W + 164 = A + c) : A ≤ 130 * W + 164 := by
  rw [h]; exact Nat.le_add_right A c

/-- **The bit-k template has length at most (n + 1)(k + 2)(130 W + 164).** -/
theorem len_le (k W n : Nat) : (LibAccSig3XorBk.tBk k W n).length ≤ (n + 1) * (k + 2) * (130 * W + 164) := by
  rw [LibAccBkLen.len_tBk]
  have hA : 4 + 2 * W ≤ 130 * W + 164 := le_split W (128 * W + 160) _ (by generalize W = b; lib_nat)
  have hB : 16 * (10 + 8 * W) ≤ 130 * W + 164 := le_split W (2 * W + 4) _ (by generalize W = b; lib_nat)
  have hC : 4 + 2 * W + (W + 2) ≤ 130 * W + 164 := le_split W (127 * W + 158) _ (by generalize W = b; lib_nat)
  have e : n * (4 + 2 * W) + (k + 2) * (4 + 2 * W) + n * ((k + 1) * (16 * (10 + 8 * W))) + W + 2
      = n * (4 + 2 * W) + n * ((k + 1) * (16 * (10 + 8 * W))) + ((k + 2) * (4 + 2 * W) + (W + 2)) := by
    generalize 4 + 2 * W = A; generalize 16 * (10 + 8 * W) = B; lib_nat
  rw [e]
  have t3 : (k + 2) * (4 + 2 * W) + (W + 2) ≤ (k + 2) * (130 * W + 164) := by
    have w2 : W + 2 ≤ (k + 2) * (W + 2) := Nat.le_mul_of_pos_left (W + 2) (Nat.succ_pos (k + 1))
    refine Nat.le_trans (Nat.add_le_add_left w2 _) ?_
    rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left _ hC
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left n hA)
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_left (k + 1) hB))) t3) (Nat.le_of_eq ?_)
  generalize 130 * W + 164 = X; lib_nat

/-- **W66deg at input length N.** An XOR of MOD_6 gates deciding Sig3Lang at length N = |tBk k W n|
    (2^k = e + 2, n + 2k + 4 <= 2^W, m (e + 2) <= n) has m^(e+2) <= 2 Kc (e+1) W_c, and N <= (n+1)(k+2)(130 W + 164). -/
theorem sig3_xor_bkN (k e n W m : Nat) (hk : 2 ^ k = e + 2) (hW : n + (k + k + 4) ≤ 2 ^ W) (hm : m * (e + 2) ≤ n)
    (a : Nat → Nat → Nat) (hw : ∀ i j, a i j < 6) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (LibAccSig3XorBk.tBk k W n).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (LibAccSig3XorBk.tBk k W n).length))) r (getB y) = true ↔ Sig3Lang y)) :
    m ^ (e + 2) ≤ 2 * LibAccBkGate.Kc (e + 1) * gsum (fun i => cX (Ns a i) (LibAccSig3XorBk.tBk k W n).length) r ∧
      (LibAccSig3XorBk.tBk k W n).length ≤ (n + 1) * (k + 2) * (130 * W + 164) :=
  ⟨LibAccSig3XorBk.sig3_xor_bk k e n W m hk hW hm a hw h r hD, len_le k W n⟩

end LibAccBkLenLe

#print axioms LibAccBkLenLe.le_split
#print axioms LibAccBkLenLe.len_le
#print axioms LibAccBkLenLe.sig3_xor_bkN
