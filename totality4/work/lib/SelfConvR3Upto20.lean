/-
  lib/SelfConvR3Upto20.lean — T46 shared library (G1397): r = 3 log-concavity for n ≤ 20 in one statement.

  X_k = C(k+2,2) A_k, S = X ⋆ X (SelfConvR3Small). For A ≥ 0 with nonnegative gapped minors (LibDPFin.Inner) and n ≤ 20:
      C(n+6,5)² S_n S_(n+2) ≤ C(n+5,5) C(n+7,5) S_(n+1)²     (S_n / C(n+5,5) log-concave on 0..22).
  Collects SelfConvR3Small (n ≤ 4), SelfConvR3Mid (5, 6), SelfConvR3Mid2 (7–10), SelfConvR3Mid3 (11–14), Mid4 (15–17), Mid5 (18–20) (generator certs/g61_r2/genupto20.py).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvR3Mid
import lib.SelfConvR3Mid2
import lib.SelfConvR3Mid5
import lib.SelfConvR3Mid4
import lib.SelfConvR3Upto

namespace LibSelfConvR3Upto20
open DetChain LibRing YMChain LibPascalLC LibSelfConvR3Small

variable {R : Type} (K : CRing R) (O : ORing K)

/-- r = 3, n ≤ 20: C(n+6,5)² S_n S_(n+2) ≤ C(n+5,5) C(n+7,5) S_(n+1)². -/
theorem r3_upto20 (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) :
    ∀ n, n ≤ 20 →
      O.le (K.mul (castN K (LibBinom.C (n + 6) 5 * LibBinom.C (n + 6) 5)) (K.mul (S K A n) (S K A (n + 2))))
        (K.mul (castN K (LibBinom.C (n + 5) 5 * LibBinom.C (n + 7) 5)) (K.mul (S K A (n + 1)) (S K A (n + 1))))
  | 0, _ => by
    have e1 : LibBinom.C (0 + 6) 5 * LibBinom.C (0 + 6) 5 = 3 * 12 := rfl
    have e2 : LibBinom.C (0 + 5) 5 * LibBinom.C (0 + 7) 5 = 3 * 7 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 3 12 7 _ _ (LibSelfConvR3Small.r2_small0 K O A h0 hi)
  | 1, _ => by
    have e1 : LibBinom.C (1 + 6) 5 * LibBinom.C (1 + 6) 5 = 21 * 21 := rfl
    have e2 : LibBinom.C (1 + 5) 5 * LibBinom.C (1 + 7) 5 = 21 * 16 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 21 21 16 _ _ (LibSelfConvR3Small.r2_small1 K O A h0 hi)
  | 2, _ => by
    have e1 : LibBinom.C (2 + 6) 5 * LibBinom.C (2 + 6) 5 = 98 * 32 := rfl
    have e2 : LibBinom.C (2 + 5) 5 * LibBinom.C (2 + 7) 5 = 98 * 27 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 98 32 27 _ _ (LibSelfConvR3Small.r2_small2 K O A h0 hi)
  | 3, _ => by
    have e1 : LibBinom.C (3 + 6) 5 * LibBinom.C (3 + 6) 5 = 1764 * 9 := rfl
    have e2 : LibBinom.C (3 + 5) 5 * LibBinom.C (3 + 7) 5 = 1764 * 8 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 1764 9 8 _ _ (LibSelfConvR3Small.r2_small3 K O A h0 hi)
  | 4, _ => by
    have e1 : LibBinom.C (4 + 6) 5 * LibBinom.C (4 + 6) 5 = 5292 * 12 := rfl
    have e2 : LibBinom.C (4 + 5) 5 * LibBinom.C (4 + 7) 5 = 5292 * 11 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 5292 12 11 _ _ (LibSelfConvR3Small.r2_small4 K O A h0 hi)
  | 5, _ => by
    have e1 : LibBinom.C (5 + 6) 5 * LibBinom.C (5 + 6) 5 = 2772 * 77 := rfl
    have e2 : LibBinom.C (5 + 5) 5 * LibBinom.C (5 + 7) 5 = 2772 * 72 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 2772 77 72 _ _ (LibSelfConvR3Mid.r3_small5 K O A h0 hi)
  | 6, _ => by
    have e1 : LibBinom.C (6 + 6) 5 * LibBinom.C (6 + 6) 5 = 6534 * 96 := rfl
    have e2 : LibBinom.C (6 + 5) 5 * LibBinom.C (6 + 7) 5 = 6534 * 91 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 6534 96 91 _ _ (LibSelfConvR3Mid.r3_small6 K O A h0 hi)
  | 7, _ => by
    have e1 : LibBinom.C (7 + 6) 5 * LibBinom.C (7 + 6) 5 = 14157 * 117 := rfl
    have e2 : LibBinom.C (7 + 5) 5 * LibBinom.C (7 + 7) 5 = 14157 * 112 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 14157 117 112 _ _ (LibSelfConvR3Mid2.r3_small7 K O A h0 hi)
  | 8, _ => by
    have e1 : LibBinom.C (8 + 6) 5 * LibBinom.C (8 + 6) 5 = 143143 * 28 := rfl
    have e2 : LibBinom.C (8 + 5) 5 * LibBinom.C (8 + 7) 5 = 143143 * 27 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 143143 28 27 _ _ (LibSelfConvR3Mid2.r3_small8 K O A h0 hi)
  | 9, _ => by
    have e1 : LibBinom.C (9 + 6) 5 * LibBinom.C (9 + 6) 5 = 273273 * 33 := rfl
    have e2 : LibBinom.C (9 + 5) 5 * LibBinom.C (9 + 7) 5 = 273273 * 32 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 273273 33 32 _ _ (LibSelfConvR3Mid2.r3_small9 K O A h0 hi)
  | 10, _ => by
    have e1 : LibBinom.C (10 + 6) 5 * LibBinom.C (10 + 6) 5 = 99372 * 192 := rfl
    have e2 : LibBinom.C (10 + 5) 5 * LibBinom.C (10 + 7) 5 = 99372 * 187 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 99372 192 187 _ _ (LibSelfConvR3Mid2.r3_small10 K O A h0 hi)
  | 11, _ => by
    have e1 : LibBinom.C (11 + 6) 5 * LibBinom.C (11 + 6) 5 = 173264 * 221 := rfl
    have e2 : LibBinom.C (11 + 5) 5 * LibBinom.C (11 + 7) 5 = 173264 * 216 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 173264 221 216 _ _ (LibSelfConvR3Mid3.r3_small11 K O A h0 hi)
  | 12, _ => by
    have e1 : LibBinom.C (12 + 6) 5 * LibBinom.C (12 + 6) 5 = 291312 * 252 := rfl
    have e2 : LibBinom.C (12 + 5) 5 * LibBinom.C (12 + 7) 5 = 291312 * 247 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 291312 252 247 _ _ (LibSelfConvR3Mid3.r3_small12 K O A h0 hi)
  | 13, _ => by
    have e1 : LibBinom.C (13 + 6) 5 * LibBinom.C (13 + 6) 5 = 2372112 * 57 := rfl
    have e2 : LibBinom.C (13 + 5) 5 * LibBinom.C (13 + 7) 5 = 2372112 * 56 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 2372112 57 56 _ _ (LibSelfConvR3Mid3.r3_small13 K O A h0 hi)
  | 14, _ => by
    have e1 : LibBinom.C (14 + 6) 5 * LibBinom.C (14 + 6) 5 = 3755844 * 64 := rfl
    have e2 : LibBinom.C (14 + 5) 5 * LibBinom.C (14 + 7) 5 = 3755844 * 63 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 3755844 64 63 _ _ (LibSelfConvR3Mid3.r3_small14 K O A h0 hi)
  | 15, _ => by
    have e1 : LibBinom.C (15 + 6) 5 * LibBinom.C (15 + 6) 5 = 1159893 * 357 := rfl
    have e2 : LibBinom.C (15 + 5) 5 * LibBinom.C (15 + 7) 5 = 1159893 * 352 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 1159893 357 352 _ _ (LibSelfConvR3Mid4.r3_small15 K O A h0 hi)
  | 16, _ => by
    have e1 : LibBinom.C (16 + 6) 5 * LibBinom.C (16 + 6) 5 = 1751211 * 396 := rfl
    have e2 : LibBinom.C (16 + 5) 5 * LibBinom.C (16 + 7) 5 = 1751211 * 391 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 1751211 396 391 _ _ (LibSelfConvR3Mid4.r3_small16 K O A h0 hi)
  | 17, _ => by
    have e1 : LibBinom.C (17 + 6) 5 * LibBinom.C (17 + 6) 5 = 2590973 * 437 := rfl
    have e2 : LibBinom.C (17 + 5) 5 * LibBinom.C (17 + 7) 5 = 2590973 * 432 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 2590973 437 432 _ _ (LibSelfConvR3Mid4.r3_small17 K O A h0 hi)
  | 18, _ => by
    have e1 : LibBinom.C (18 + 6) 5 * LibBinom.C (18 + 6) 5 = 18818646 * 96 := rfl
    have e2 : LibBinom.C (18 + 5) 5 * LibBinom.C (18 + 7) 5 = 18818646 * 95 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 18818646 96 95 _ _ (LibSelfConvR3Mid5.r3_small18 K O A h0 hi)
  | 19, _ => by
    have e1 : LibBinom.C (19 + 6) 5 * LibBinom.C (19 + 6) 5 = 26883780 * 105 := rfl
    have e2 : LibBinom.C (19 + 5) 5 * LibBinom.C (19 + 7) 5 = 26883780 * 104 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 26883780 105 104 _ _ (LibSelfConvR3Mid5.r3_small19 K O A h0 hi)
  | 20, _ => by
    have e1 : LibBinom.C (20 + 6) 5 * LibBinom.C (20 + 6) 5 = 7564700 * 572 := rfl
    have e2 : LibBinom.C (20 + 5) 5 * LibBinom.C (20 + 7) 5 = 7564700 * 567 := rfl
    rw [e1, e2]
    exact LibSelfConvR3Upto.sc K O 7564700 572 567 _ _ (LibSelfConvR3Mid5.r3_small20 K O A h0 hi)
  | n + 21, h => absurd (Nat.le_trans (Nat.le_add_left 21 n) h) (Nat.not_succ_le_self 20)

end LibSelfConvR3Upto20

#print axioms LibSelfConvR3Upto20.r3_upto20
