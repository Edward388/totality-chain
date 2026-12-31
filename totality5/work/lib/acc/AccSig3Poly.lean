/-
  lib/acc/AccSig3Poly.lean — T46 shared library, P vs NP cell 5' (round 1159, W66deg in polynomial form).
  For every t: with 2^(t+1) = e + 2, n = m (e + 2), W <= n and n + 2(t+1) + 4 <= 2^W, an XOR of MOD_6 gates
  (weights < 6) deciding Sig3Lang at input length N = |tBk (t+1) W n| has
    N^(2^t) <= (588 (t + 3) (e + 2)^2)^(2^t) * 2 Kc(e+1) * (wires)          (sig3_xor_poly)
  so for each fixed degree the wire count is at least a constant times N^(2^t): no polynomial bound holds.
  Proof: LibAccBkLenLe.sig3_xor_bkN (m^(e+2) <= 2 Kc(e+1) W_c and N <= (n+1)(t+3)(130 W + 164)), N <= C m^2 (len_sq),
  then raise to the power 2^t (powL, mulP, powSq2).
    mulP, powL, powSq, powSq2, len_sq, sig3_xor_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBkLenLe
namespace LibAccSig3Poly
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccSig3Bin (Sig3Lang)
open LibAccTop6G (getB)

theorem mulP (a b : Nat) : ∀ t, (a * b) ^ t = a ^ t * b ^ t
  | 0 => rfl
  | t + 1 => by
    show (a * b) ^ t * (a * b) = (a ^ t * a) * (b ^ t * b)
    rw [mulP a b t]
    generalize a ^ t = x; generalize b ^ t = y
    lib_nat

theorem powL {a b : Nat} (h : a ≤ b) : ∀ t, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (powL h t) h

theorem powSq (m : Nat) : ∀ t, m ^ (2 * t) = (m * m) ^ t
  | 0 => rfl
  | t + 1 => by
    show m ^ (2 * t) * m * m = (m * m) ^ t * (m * m)
    rw [← powSq m t]
    generalize m ^ (2 * t) = x
    lib_nat

theorem powSq2 (m : Nat) : ∀ x, m ^ (x * 2) = (m * m) ^ x
  | 0 => rfl
  | x + 1 => by
    have e1 : (x + 1) * 2 = x * 2 + 1 + 1 := by lib_nat
    rw [e1]
    show m ^ (x * 2) * m * m = (m * m) ^ x * (m * m)
    rw [← powSq2 m x]
    generalize m ^ (x * 2) = y
    lib_nat

/-- The template length is at most C m^2 with C = 588 (t + 3) (e + 2)^2, when W <= n = m (e + 2) and m >= 1. -/
theorem len_sq (t e m W N : Nat) (hm : 1 ≤ m) (hWn : W ≤ m * (e + 2))
    (hN : N ≤ (m * (e + 2) + 1) * (t + 1 + 2) * (130 * W + 164)) :
    N ≤ 588 * (t + 3) * ((e + 2) * (e + 2)) * (m * m) := by
  have h1 : 1 ≤ m * (e + 2) := Nat.mul_le_mul hm (Nat.le_add_left 1 (e + 1))
  have hA : m * (e + 2) + 1 ≤ 2 * (m * (e + 2)) := by
    have := Nat.add_le_add_left h1 (m * (e + 2))
    exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))
  have hB : 130 * W + 164 ≤ 294 * (m * (e + 2)) := by
    have u : 130 * W ≤ 130 * (m * (e + 2)) := Nat.mul_le_mul_left 130 hWn
    have v : 164 ≤ 164 * (m * (e + 2)) := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 164).symm) (Nat.mul_le_mul_left 164 h1)
    exact Nat.le_trans (Nat.add_le_add u v) (Nat.le_of_eq (by lib_nat))
  have hC := Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.le_refl (t + 1 + 2))) hB
  refine Nat.le_trans hN (Nat.le_trans hC (Nat.le_of_eq ?_))
  show 2 * (m * (e + 2)) * (t + 1 + 2) * (294 * (m * (e + 2))) = 588 * (t + 1 + 2) * ((e + 2) * (e + 2)) * (m * m)
  generalize e + 2 = d
  generalize t + 1 + 2 = s
  lib_nat

/-- **Sigma_3-SAT needs N^(2^t) / C wires from XOR-of-MOD_6 depth-2 circuits, for every t.** With 2^(t+1) = e + 2,
n = m (e + 2), W <= n and n + 2(t+1) + 4 <= 2^W, an XOR of MOD_6 gates (weights < 6) deciding Sig3Lang at length
N = |tBk (t+1) W n| has N^(2^t) <= (588 (t + 3) (e + 2)^2)^(2^t) * 2 Kc(e+1) * (wires). -/
theorem sig3_xor_poly (t e m W : Nat) (hk : 2 ^ (t + 1) = e + 2) (hm : 1 ≤ m) (hWn : W ≤ m * (e + 2))
    (hW : m * (e + 2) + (t + 1 + (t + 1) + 4) ≤ 2 ^ W)
    (a : Nat → Nat → Nat) (hw : ∀ i j, a i j < 6) (h : Nat → Nat → Bool) (r : Nat)
    (hD : ∀ y : List Bool, y.length = (LibAccSig3XorBk.tBk (t + 1) W (m * (e + 2))).length →
      (xsF (fun i y => h i (md 6 (sw (a i) y (LibAccSig3XorBk.tBk (t + 1) W (m * (e + 2))).length))) r (getB y) = true ↔ Sig3Lang y)) :
    (LibAccSig3XorBk.tBk (t + 1) W (m * (e + 2))).length ^ (2 ^ t) ≤
      (588 * (t + 3) * ((e + 2) * (e + 2))) ^ (2 ^ t) *
        (2 * LibAccBkGate.Kc (e + 1) * gsum (fun i => cX (Ns a i) (LibAccSig3XorBk.tBk (t + 1) W (m * (e + 2))).length) r) := by
  have hb := LibAccBkLenLe.sig3_xor_bkN (t + 1) e (m * (e + 2)) W m hk hW (Nat.le_refl _) a hw h r hD
  have hl := len_sq t e m W _ hm hWn hb.2
  have hp := powL hl (2 ^ t)
  rw [mulP] at hp
  have hm2 : (m * m) ^ (2 ^ t) = m ^ (e + 2) := by
    rw [← hk, ← powSq2 m (2 ^ t)]
    rfl
  rw [hm2] at hp
  exact Nat.le_trans hp (Nat.mul_le_mul_left _ hb.1)

end LibAccSig3Poly

#print axioms LibAccSig3Poly.mulP
#print axioms LibAccSig3Poly.powL
#print axioms LibAccSig3Poly.powSq
#print axioms LibAccSig3Poly.powSq2
#print axioms LibAccSig3Poly.len_sq
#print axioms LibAccSig3Poly.sig3_xor_poly
