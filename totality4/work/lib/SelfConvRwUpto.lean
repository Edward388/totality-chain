/-
  lib/SelfConvRwUpto.lean — T46 shared library (G1396): weights r = 4, 5, n ≤ 8, in one statement each.

  X_k = C(k+r−1,r−1) A_k, S = X ⋆ X (SelfConvRw4: Xw, Sw). For A ≥ 0 with nonnegative gapped minors (LibDPFin.Inner):
      w4_upto   C(n+8,7)² S_n S_(n+2) ≤ C(n+7,7) C(n+9,7) S_(n+1)²     (n ≤ 8)
      w5_upto   C(n+10,9)² S_n S_(n+2) ≤ C(n+9,9) C(n+11,9) S_(n+1)²   (n ≤ 8)
  i.e. S_n / C(n+2r−1, 2r−1) log-concave there (generator certs/g61_r2/genuptow.py).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvRw5
import lib.SelfConvR3Upto

namespace LibSelfConvRwUpto
open DetChain LibRing YMChain LibPascalLC LibSelfConvR3Small LibSelfConvRw4

variable {R : Type} (K : CRing R) (O : ORing K)

/-- weight r = 4, n ≤ 8: C(n+8,7)² S_n S_(n+2) ≤ C(n+7,7) C(n+9,7) S_(n+1)², X_k = C(k+3,3) A_k. -/
theorem w4_upto (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    ∀ n, n ≤ 8 →
      O.le (K.mul (castN K (LibBinom.C (n + 8) 7 * LibBinom.C (n + 8) 7)) (K.mul (Sw K 3 A n) (Sw K 3 A (n + 2))))
        (K.mul (castN K (LibBinom.C (n + 7) 7 * LibBinom.C (n + 9) 7)) (K.mul (Sw K 3 A (n + 1)) (Sw K 3 A (n + 1))))
  | 0, _ => by
    have e1 : LibBinom.C (0 + 8) 7 * LibBinom.C (0 + 8) 7 = 4 * 16 := rfl
    have e2 : LibBinom.C (0 + 7) 7 * LibBinom.C (0 + 9) 7 = 4 * 9 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 4 16 9 _ _ (LibSelfConvRw4.w4_small0 K O A h0 hi)
  | 1, _ => by
    have e1 : LibBinom.C (1 + 8) 7 * LibBinom.C (1 + 8) 7 = 48 * 27 := rfl
    have e2 : LibBinom.C (1 + 7) 7 * LibBinom.C (1 + 9) 7 = 48 * 20 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 48 27 20 _ _ (LibSelfConvRw4.w4_small1 K O A h0 hi)
  | 2, _ => by
    have e1 : LibBinom.C (2 + 8) 7 * LibBinom.C (2 + 8) 7 = 360 * 40 := rfl
    have e2 : LibBinom.C (2 + 7) 7 * LibBinom.C (2 + 9) 7 = 360 * 33 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 360 40 33 _ _ (LibSelfConvRw4.w4_small2 K O A h0 hi)
  | 3, _ => by
    have e1 : LibBinom.C (3 + 8) 7 * LibBinom.C (3 + 8) 7 = 1980 * 55 := rfl
    have e2 : LibBinom.C (3 + 7) 7 * LibBinom.C (3 + 9) 7 = 1980 * 48 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 1980 55 48 _ _ (LibSelfConvRw4.w4_small3 K O A h0 hi)
  | 4, _ => by
    have e1 : LibBinom.C (4 + 8) 7 * LibBinom.C (4 + 8) 7 = 8712 * 72 := rfl
    have e2 : LibBinom.C (4 + 7) 7 * LibBinom.C (4 + 9) 7 = 8712 * 65 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 8712 72 65 _ _ (LibSelfConvRw4.w4_small4 K O A h0 hi)
  | 5, _ => by
    have e1 : LibBinom.C (5 + 8) 7 * LibBinom.C (5 + 8) 7 = 226512 * 13 := rfl
    have e2 : LibBinom.C (5 + 7) 7 * LibBinom.C (5 + 9) 7 = 226512 * 12 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 226512 13 12 _ _ (LibSelfConvRw4.w4_small5 K O A h0 hi)
  | 6, _ => by
    have e1 : LibBinom.C (6 + 8) 7 * LibBinom.C (6 + 8) 7 = 736164 * 16 := rfl
    have e2 : LibBinom.C (6 + 7) 7 * LibBinom.C (6 + 9) 7 = 736164 * 15 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 736164 16 15 _ _ (LibSelfConvRw4.w4_small6 K O A h0 hi)
  | 7, _ => by
    have e1 : LibBinom.C (7 + 8) 7 * LibBinom.C (7 + 8) 7 = 306735 * 135 := rfl
    have e2 : LibBinom.C (7 + 7) 7 * LibBinom.C (7 + 9) 7 = 306735 * 128 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 306735 135 128 _ _ (LibSelfConvRw4.w4_small7 K O A h0 hi)
  | 8, _ => by
    have e1 : LibBinom.C (8 + 8) 7 * LibBinom.C (8 + 8) 7 = 817960 * 160 := rfl
    have e2 : LibBinom.C (8 + 7) 7 * LibBinom.C (8 + 9) 7 = 817960 * 153 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 817960 160 153 _ _ (LibSelfConvRw4.w4_small8 K O A h0 hi)
  | n + 9, h => absurd (Nat.le_trans (Nat.le_add_left 9 n) h) (Nat.not_succ_le_self 8)

/-- weight r = 5, n ≤ 8: C(n+10,9)² S_n S_(n+2) ≤ C(n+9,9) C(n+11,9) S_(n+1)², X_k = C(k+4,4) A_k. -/
theorem w5_upto (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    ∀ n, n ≤ 8 →
      O.le (K.mul (castN K (LibBinom.C (n + 10) 9 * LibBinom.C (n + 10) 9)) (K.mul (Sw K 4 A n) (Sw K 4 A (n + 2))))
        (K.mul (castN K (LibBinom.C (n + 9) 9 * LibBinom.C (n + 11) 9)) (K.mul (Sw K 4 A (n + 1)) (Sw K 4 A (n + 1))))
  | 0, _ => by
    have e1 : LibBinom.C (0 + 10) 9 * LibBinom.C (0 + 10) 9 = 5 * 20 := rfl
    have e2 : LibBinom.C (0 + 9) 9 * LibBinom.C (0 + 11) 9 = 5 * 11 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 5 20 11 _ _ (LibSelfConvRw5.w5_small0 K O A h0 hi)
  | 1, _ => by
    have e1 : LibBinom.C (1 + 10) 9 * LibBinom.C (1 + 10) 9 = 275 * 11 := rfl
    have e2 : LibBinom.C (1 + 9) 9 * LibBinom.C (1 + 11) 9 = 275 * 8 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 275 11 8 _ _ (LibSelfConvRw5.w5_small1 K O A h0 hi)
  | 2, _ => by
    have e1 : LibBinom.C (2 + 10) 9 * LibBinom.C (2 + 10) 9 = 3025 * 16 := rfl
    have e2 : LibBinom.C (2 + 9) 9 * LibBinom.C (2 + 11) 9 = 3025 * 13 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 3025 16 13 _ _ (LibSelfConvRw5.w5_small2 K O A h0 hi)
  | 3, _ => by
    have e1 : LibBinom.C (3 + 10) 9 * LibBinom.C (3 + 10) 9 = 7865 * 65 := rfl
    have e2 : LibBinom.C (3 + 9) 9 * LibBinom.C (3 + 11) 9 = 7865 * 56 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 7865 65 56 _ _ (LibSelfConvRw5.w5_small3 K O A h0 hi)
  | 4, _ => by
    have e1 : LibBinom.C (4 + 10) 9 * LibBinom.C (4 + 10) 9 = 143143 * 28 := rfl
    have e2 : LibBinom.C (4 + 9) 9 * LibBinom.C (4 + 11) 9 = 143143 * 25 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 143143 28 25 _ _ (LibSelfConvRw5.w5_small4 K O A h0 hi)
  | 5, _ => by
    have e1 : LibBinom.C (5 + 10) 9 * LibBinom.C (5 + 10) 9 = 715715 * 35 := rfl
    have e2 : LibBinom.C (5 + 9) 9 * LibBinom.C (5 + 11) 9 = 715715 * 32 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 715715 35 32 _ _ (LibSelfConvRw5.w5_small5 K O A h0 hi)
  | 6, _ => by
    have e1 : LibBinom.C (6 + 10) 9 * LibBinom.C (6 + 10) 9 = 1022450 * 128 := rfl
    have e2 : LibBinom.C (6 + 9) 9 * LibBinom.C (6 + 11) 9 = 1022450 * 119 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 1022450 128 119 _ _ (LibSelfConvRw5.w5_small6 K O A h0 hi)
  | 7, _ => by
    have e1 : LibBinom.C (7 + 10) 9 * LibBinom.C (7 + 10) 9 = 34763300 * 17 := rfl
    have e2 : LibBinom.C (7 + 9) 9 * LibBinom.C (7 + 11) 9 = 34763300 * 16 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 34763300 17 16 _ _ (LibSelfConvRw5.w5_small7 K O A h0 hi)
  | 8, _ => by
    have e1 : LibBinom.C (8 + 10) 9 * LibBinom.C (8 + 10) 9 = 118195220 * 20 := rfl
    have e2 : LibBinom.C (8 + 9) 9 * LibBinom.C (8 + 11) 9 = 118195220 * 19 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 118195220 20 19 _ _ (LibSelfConvRw5.w5_small8 K O A h0 hi)
  | n + 9, h => absurd (Nat.le_trans (Nat.le_add_left 9 n) h) (Nat.not_succ_le_self 8)

end LibSelfConvRwUpto

#print axioms LibSelfConvRwUpto.w4_upto
#print axioms LibSelfConvRwUpto.w5_upto
