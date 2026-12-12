/-
  lang/DH67 — T48/T50: **the Dedekind–Hasse step in ℤ[(1 + √−67)/2]**: from a two-step remainder r there are s ∈ {1, 2, 3, 4}
  (by the size of |r₂| relative to N, via linear bounds 1000B > 211N etc. from 3N² ≤ 67B²) and rescues at the half, third and
  quarter points (resc2, resc3, resc4; table computed numerically) with N(sr − eN) < N², = 0 only for s = 1.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc67
import lang.Euc19
import lang.EisPrim
import lang.Sq2Prim8
import lang.DH43

namespace Euc67

open FTAChain DetChain LibInt

theorem nrm_pair (n : Nat) : nrm (Int.ofNat n, 0) = n * n := Int.ofNat.inj (by rw [nrm_cast]; show Int.ofNat n * Int.ofNat n + Int.ofNat n * 0 + 17 * (0 * 0) = Int.ofNat n * Int.ofNat n; lib_int)

/-- b·Y² ≤ a·X², a q² < b p², Y > 0 ⇒ qY < pX. -/
theorem lin_lb (a b p q X Y : Nat) (h : b * (Y * Y) ≤ a * (X * X)) (hc : a * (q * q) < b * (p * p)) (hY : 0 < Y) : q * Y < p * X := by
  cases Nat.lt_or_ge (q * Y) (p * X) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    have s1 : (p * X) * (p * X) ≤ (q * Y) * (q * Y) := Nat.mul_le_mul h' h'
    have s2 : (p * p) * (b * (Y * Y)) ≤ (p * p) * (a * (X * X)) := Nat.mul_le_mul_left _ h
    have s3 : a * ((p * X) * (p * X)) ≤ a * ((q * Y) * (q * Y)) := Nat.mul_le_mul_left a s1
    have s4 : (a * (q * q)) * (Y * Y) < (b * (p * p)) * (Y * Y) := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos hY hY)
    have : (b * (p * p)) * (Y * Y) < (b * (p * p)) * (Y * Y) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s2 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s3 (Nat.le_of_eq (by lib_nat)))))) s4
    exact Nat.lt_irrefl _ this

/-- pW < qY, a q² < b p² ⇒ a W² < b Y². -/
theorem sq_ub (a b p q W Y : Nat) (h : p * W < q * Y) (hc : a * (q * q) < b * (p * p)) : a * (W * W) < b * (Y * Y) := by
  cases Nat.lt_or_ge (a * (W * W)) (b * (Y * Y)) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    have s1 : (p * W) * (p * W) ≤ (q * Y) * (q * Y) := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
    have hY : 0 < Y := by
      cases Y with
      | zero => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_eq (Nat.mul_zero q))) (Nat.not_lt_zero _)
      | succ y => exact Nat.zero_lt_succ y
    have s2 : (p * p) * (b * (Y * Y)) ≤ (p * p) * (a * (W * W)) := Nat.mul_le_mul_left _ h'
    have s3 : a * ((p * W) * (p * W)) ≤ a * ((q * Y) * (q * Y)) := Nat.mul_le_mul_left a s1
    have s4 : (a * (q * q)) * (Y * Y) < (b * (p * p)) * (Y * Y) := Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos hY hY)
    have : (b * (p * p)) * (Y * Y) < (b * (p * p)) * (Y * Y) :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s2 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s3 (Nat.le_of_eq (by lib_nat)))))) s4
    exact Nat.lt_irrefl _ this

theorem resc2 (B : Nat) (d1 d2 N : Int) (hNB : N = 2 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1) :
    ∃ s e : Int × Int, ∃ c : Nat, c < 2 ∧ 0 < c ∧ (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (N, 0))) = (Int.ofNat (c * B), 0) := by
  rcases GaussInt.int_even_odd d1 with ⟨q, hq⟩ | ⟨q, hq⟩ <;> rcases hd2 with e2 | e2
  · refine ⟨(-1, 1), (q * -1 + -9, q * 1 + 0), 1, (show 1 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 0)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + -9) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + -9) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, 1), (q * -1 + 8, q * 1 + 0), 1, (show 1 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 0)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + 8) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + 8) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + 8, q * -1 + -1), 1, (show 1 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 0)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + 8) * N + -((q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + 8) * 0 + (q * -1 + -1) * N + (q * -1 + -1) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + -9, q * -1 + 0), 1, (show 1 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 0)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + -9) * N + -((q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + -9) * 0 + (q * -1 + 0) * N + (q * -1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int

theorem resc3 (B : Nat) (d1 d2 N : Int) (hNB : N = 3 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1) :
    ∃ s e : Int × Int, ∃ c : Nat, c < 3 ∧ 0 < c ∧ (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (N, 0))) = (Int.ofNat (c * B), 0) := by
  obtain ⟨q, hq | hq | hq⟩ := EisPrim.res3 d1 <;> rcases hd2 with e2 | e2
  · refine ⟨(-1, 1), (q * -1 + -6, q * 1 + 0), 1, (show 1 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 1)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + -6) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + -6) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, 1), (q * -1 + 5, q * 1 + 0), 2, (show 2 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 0)), (show 0 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 1)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + 5) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + 5) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), (q * -2 + -7, q * 1 + 0), 2, (show 2 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 0)), (show 0 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 1)), ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -2 + -7) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -2 + -7) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + -6, q * -1 + 0), 1, (show 1 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 1)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + -6) * N + -((q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + -6) * 0 + (q * -1 + 0) * N + (q * -1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), ((q + -1) * 0 + 5, (q + -1) * -1 + -1), 2, (show 2 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 0)), (show 0 < 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 1)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -(((q + -1) * 0 + 5) * N + -(((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -(((q + -1) * 0 + 5) * 0 + ((q + -1) * -1 + -1) * N + ((q + -1) * -1 + -1) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), ((q + -1) * -2 + 4, (q + -1) * 1 + 1), 1, (show 1 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 1)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -(((q + -1) * -2 + 4) * N + -(((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -(((q + -1) * -2 + 4) * 0 + ((q + -1) * 1 + 1) * N + ((q + -1) * 1 + 1) * 0) = 0
      rw [hq, e2, hNB]; lib_int

theorem resc4 (B : Nat) (d1 d2 N : Int) (hNB : N = 4 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1) :
    ∃ s e : Int × Int, ∃ c : Nat, c < 4 ∧ 0 < c ∧ (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (N, 0))) = (Int.ofNat (c * B), 0) := by
  obtain ⟨q, hq | hq | hq | hq⟩ := Sq2Prim8.mod4 d1 <;> rcases hd2 with e2 | e2
  · refine ⟨(-1, 1), (q * -1 + -5, q * 1 + 0), 3, (show 3 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 0)), (show 0 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 2)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + -5) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (3 * B)
      rw [hq, e2, hNB]; show _ = 3 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + -5) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, 1), (q * -1 + 4, q * 1 + 0), 1, (show 1 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + 4) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + 4) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), (q * -2 + -5, q * 1 + 0), 1, (show 1 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -2 + -5) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -2 + -5) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + -5, q * -1 + 0), 3, (show 3 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 0)), (show 0 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 2)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + -5) * N + -((q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0)) = Int.ofNat (3 * B)
      rw [hq, e2, hNB]; show _ = 3 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + -5) * 0 + (q * -1 + 0) * N + (q * -1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, -1), (q * -1 + 3, q * -1 + -1), 3, (show 3 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 0)), (show 0 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 2)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * -1 + 3) * N + -((q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0)) = Int.ofNat (3 * B)
      rw [hq, e2, hNB]; show _ = 3 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * -1 + 3) * 0 + (q * -1 + -1) * N + (q * -1 + -1) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, -1), (q * -1 + -5, q * -1 + 0), 1, (show 1 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * -1 + -5) * N + -((q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * -1 + -5) * 0 + (q * -1 + 0) * N + (q * -1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + 4, q * -1 + -1), 1, (show 1 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 2)), (show 0 < 1 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 0)), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + 4) * N + -((q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0 + (q * -1 + -1) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + 4) * 0 + (q * -1 + -1) * N + (q * -1 + -1) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), (q * -2 + 2, q * 1 + 1), 3, (show 3 < 4 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_add_left 4 0)), (show 0 < 3 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_left 1 2)), ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -2 + 2) * N + -((q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0 + (q * 1 + 1) * 0)) = Int.ofNat (3 * B)
      rw [hq, e2, hNB]; show _ = 3 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -2 + 2) * 0 + (q * 1 + 1) * N + (q * 1 + 1) * 0) = 0
      rw [hq, e2, hNB]; lib_int

theorem kcancel (k : Nat) (a c : Int) (h : Int.ofNat (k + 1) * a = Int.ofNat (k + 1) * c) : a = c := by
  have h0 : Int.ofNat (k + 1) * (a + -c) = 0 := by rw [show Int.ofNat (k + 1) * (a + -c) = Int.ofNat (k + 1) * a + -(Int.ofNat (k + 1) * c) by lib_int, h]; lib_int
  cases int_noZD _ _ h0 with
  | inl e => exact absurd (Int.ofNat.inj e) (fun e => Nat.noConfusion e)
  | inr e => calc a = (a + -c) + c := by lib_int
      _ = c := by rw [e]; show (0 : Int) + c = c; lib_int

/-- One branch: multiplier k + 1 with |(k+1) r₂ − d₂N| = w, 67w² < 3N². -/
theorem branch (N0 : Nat) (r1 r2 d2 : Int) (B k : Nat) (hr2 : r2 = d2 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1)
    (w : Nat) (hw : Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = w) (hb : 67 * (w * w) < 3 * ((N0 + 1) * (N0 + 1)))
    (resc : ∀ d1 : Int, Int.ofNat (N0 + 1) = Int.ofNat (k + 1) * Int.ofNat B → ∃ s e : Int × Int, ∃ c : Nat, c < k + 1 ∧ 0 < c ∧
      (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Int.ofNat (c * B), 0)) :
    ∃ s e : Int × Int, nrm ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring67.ring67 LibInt.intR).zero → s = (Ring67.ring67 LibInt.intR).one) := by
  have hdd : d2 * d2 = 1 := by rcases hd2 with e | e <;> rw [e] <;> rfl
  have e2N : Int.ofNat (2 * N0 + 1 + 1) = 2 * Int.ofNat (N0 + 1) := by show 2 * Int.ofNat N0 + 1 + 1 = 2 * (Int.ofNat N0 + 1); lib_int
  obtain ⟨d1, t', hrd, hb1⟩ := GaussEuclid.rnd (Int.ofNat (k + 1) * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1))) (2 * N0 + 1)
  have hrd' : 2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = t' := by
    calc 2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = Int.ofNat (k + 1) * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1)) + -(d1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
      _ = t' := by rw [hrd, e2N]; lib_int
  have hT' : Int.natAbs t' ≤ N0 + 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hb1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
  have hexpr : (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Int.ofNat (k + 1), 0) (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul (d1, d2) (Int.ofNat (N0 + 1), 0))) = (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)), Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) := by
    apply Prod.ext
    · show Int.ofNat (k + 1) * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) + -(d1 * Int.ofNat (N0 + 1) + -(d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0)) = Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)); lib_int
    · show Int.ofNat (k + 1) * r2 + 0 * r1 + 0 * r2 + -(d1 * 0 + d2 * Int.ofNat (N0 + 1) + d2 * 0) = Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)); lib_int
  by_cases hz : (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)), Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = (Ring67.ring67 LibInt.intR).zero
  · have z1 : Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.fst hz
    have z2 : Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.snd hz
    have hNk : Int.ofNat (N0 + 1) = Int.ofNat (k + 1) * Int.ofNat B := by
      calc Int.ofNat (N0 + 1) = d2 * d2 * Int.ofNat (N0 + 1) := by rw [hdd]; lib_int
        _ = d2 * (Int.ofNat (k + 1) * r2) := by rw [show Int.ofNat (k + 1) * r2 = d2 * Int.ofNat (N0 + 1) by rw [show Int.ofNat (k + 1) * r2 = Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)) + d2 * Int.ofNat (N0 + 1) by lib_int, z2]; lib_int]; lib_int
        _ = Int.ofNat (k + 1) * Int.ofNat B := by rw [hr2, show d2 * (Int.ofNat (k + 1) * (d2 * Int.ofNat B)) = Int.ofNat (k + 1) * (d2 * d2) * Int.ofNat B by lib_int, hdd]; lib_int
    have hr1 : r1 = d1 * Int.ofNat B := kcancel k _ _ (by
      calc Int.ofNat (k + 1) * r1 = Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)) + d1 * Int.ofNat (N0 + 1) := by lib_int
        _ = Int.ofNat (k + 1) * (d1 * Int.ofNat B) := by rw [z1, hNk]; lib_int)
    have hNn : N0 + 1 = (k + 1) * B := Int.ofNat.inj hNk
    have hB0 : B ≠ 0 := fun e => by rw [e] at hNn; exact Nat.noConfusion (hNn.trans (Nat.mul_zero _))
    obtain ⟨sv, ev, c, hck, hc0, he⟩ := resc d1 hNk
    rw [← hr1, ← hr2] at he
    refine ⟨sv, ev, ?_, fun h0 => ?_⟩
    · rw [he, nrm_pair, hNn]
      have : c * B < (k + 1) * B := Nat.mul_lt_mul_of_pos_right hck (Nat.pos_of_ne_zero hB0)
      exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt this) this (Nat.lt_of_le_of_lt (Nat.zero_le _) this) |> fun h => Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt this) (Nat.le_refl _)) (Nat.mul_lt_mul_of_pos_left this (Nat.lt_of_le_of_lt (Nat.zero_le _) this))
    · exfalso
      have : Int.ofNat (c * B) = 0 := congrArg Prod.fst (he.symm.trans h0)
      have h1 : c * B = 0 := Int.ofNat.inj this
      cases nat_mul_zero _ _ h1 with
      | inl e => rw [e] at hc0; exact Nat.lt_irrefl 0 hc0
      | inr e => exact hB0 e
  · refine ⟨(Int.ofNat (k + 1), 0), (d1, d2), ?_, fun h0 => absurd (hexpr.symm.trans h0) hz⟩
    rw [hexpr]
    apply nrm_lt
    show Int.natAbs (2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)))) * Int.natAbs (2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))))
      + 67 * (Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) * Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)))) < _
    rw [hrd', hw]
    calc Int.natAbs t' * Int.natAbs t' + 67 * (w * w) < (N0 + 1) * (N0 + 1) + 3 * ((N0 + 1) * (N0 + 1)) := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul hT' hT') hb
      _ = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat

theorem nlt (a k : Nat) : a < a + k + 1 := Nat.succ_le_succ (Nat.le_add_right a k)

theorem lt_cancel (a b c : Nat) (h : a + c < b + c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl h' => exact h'
  | inr h' => exact absurd h (Nat.not_lt_of_ge (Nat.add_le_add_right h' c))

theorem absw (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (X : Int) (w : Nat) (hX : X = d2 * Int.ofNat w ∨ X = -(d2 * Int.ofNat w)) : Int.natAbs X = w := by
  rcases hd2 with e | e <;> rcases hX with h | h <;> rw [h, e]
  · show Int.natAbs (1 * Int.ofNat w) = w; rw [show 1 * Int.ofNat w = Int.ofNat w by lib_int]; rfl
  · show Int.natAbs (-(1 * Int.ofNat w)) = w; rw [show -(1 * Int.ofNat w) = -Int.ofNat w by lib_int]; exact Int.natAbs_neg _
  · show Int.natAbs (-1 * Int.ofNat w) = w; rw [show -1 * Int.ofNat w = -Int.ofNat w by lib_int]; exact Int.natAbs_neg _
  · show Int.natAbs (-(-1 * Int.ofNat w)) = w; rw [show -(-1 * Int.ofNat w) = Int.ofNat w by lib_int]; rfl

set_option maxHeartbeats 0 in
/-- **The Dedekind–Hasse step on a remainder (d = 67).** -/
theorem dh67_r (N0 : Nat) (r1 r2 : Int) (h2 : 2 * Int.natAbs r2 ≤ N0 + 1) (ht : Int.natAbs (2 * r1 + r2) ≤ N0 + 1) :
    ∃ s e : Int × Int, nrm ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul s (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring67.ring67 LibInt.intR).zero → s = (Ring67.ring67 LibInt.intR).one) := by
  have h4 := four_nrm (r1, r2)
  generalize hT : Int.natAbs (2 * r1 + r2) = T at h4 ht
  generalize hB : Int.natAbs r2 = B at h4 h2
  have h4' : 4 * nrm (r1, r2) = T * T + 67 * (B * B) := h4
  cases Nat.lt_or_ge (T * T + 67 * (B * B)) (4 * ((N0 + 1) * (N0 + 1))) with
  | inl hl =>
    refine ⟨(Ring67.ring67 LibInt.intR).one, (Ring67.ring67 LibInt.intR).zero, ?_, fun _ => rfl⟩
    have e : (Ring67.ring67 LibInt.intR).add ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).one (r1, r2)) ((Ring67.ring67 LibInt.intR).neg ((Ring67.ring67 LibInt.intR).mul (Ring67.ring67 LibInt.intR).zero (Int.ofNat (N0 + 1), 0))) = (r1, r2) := by lib_ring
    rw [e]
    exact nrm_lt (r1, r2) (N0 + 1) (by rw [hT, hB]; exact hl)
  | inr hg =>
    have h3 : 3 * ((N0 + 1) * (N0 + 1)) ≤ 67 * (B * B) := GaussEuclid.le_cancel _ _ ((N0 + 1) * (N0 + 1)) (by
      calc 3 * ((N0 + 1) * (N0 + 1)) + (N0 + 1) * (N0 + 1) = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat
        _ ≤ T * T + 67 * (B * B) := hg
        _ ≤ (N0 + 1) * (N0 + 1) + 67 * (B * B) := Nat.add_le_add_right (Nat.mul_le_mul ht ht) _
        _ = 67 * (B * B) + (N0 + 1) * (N0 + 1) := by lib_nat)
    have lb1 : 4 * (N0 + 1) < 19 * B := lin_lb 67 3 19 4 B (N0 + 1) h3 (nlt 1072 10) (Nat.zero_lt_succ N0)
    obtain ⟨u, hu⟩ := EisEuclid.le_dest _ _ h2
    have hN : N0 + 1 = 2 * B + u := by rw [← hu]; lib_nat
    have hNi : Int.ofNat (N0 + 1) = 2 * Int.ofNat B + Int.ofNat u := congrArg Int.ofNat hN
    have hsg : ∃ d2 : Int, (d2 = 1 ∨ d2 = -1) ∧ r2 = d2 * Int.ofNat B := by
      rcases EisEuclid.sgn r2 with e | e
      · exact ⟨1, Or.inl rfl, by rw [e, hB]; lib_int⟩
      · exact ⟨-1, Or.inr rfl, by rw [e, hB]; lib_int⟩
    obtain ⟨d2, hd2, hr2⟩ := hsg
    cases Nat.lt_or_ge (67 * (u * u)) (3 * ((N0 + 1) * (N0 + 1))) with
    | inl hu2 =>
      exact branch N0 r1 r2 d2 B 1 hr2 hd2 u (absw d2 hd2 _ u (Or.inr (by rw [hr2, hNi]; show 2 * (d2 * Int.ofNat B) + -(d2 * (2 * Int.ofNat B + Int.ofNat u)) = _; lib_int))) hu2
        (fun d1 hk => resc2 B d1 d2 _ (by rw [hk]; rfl) hd2)
    | inr hu3 =>
      have lb2 : 4 * (N0 + 1) < 19 * u := lin_lb 67 3 19 4 u (N0 + 1) hu3 (nlt 1072 10) (Nat.zero_lt_succ N0)
      cases Nat.le_total u B with
      | inl huB =>
        obtain ⟨v, hv⟩ := EisEuclid.le_dest _ _ huB
        -- B = v + u, N = 3u + 2v
        have l3 : 3 * (4 * (N0 + 1)) < 3 * (19 * u) := Nat.mul_lt_mul_of_pos_left lb2 (Nat.zero_lt_succ 2)
        have hlin : 38 * v < 7 * (N0 + 1) := lt_cancel _ _ (12 * (N0 + 1)) (by
          calc 38 * v + 12 * (N0 + 1) = 38 * v + 3 * (4 * (N0 + 1)) := by lib_nat
            _ < 38 * v + 3 * (19 * u) := Nat.add_lt_add_left l3 _
            _ = 7 * (N0 + 1) + 12 * (N0 + 1) := by rw [hN, ← hv]; lib_nat)
        have hb : 67 * (v * v) < 3 * ((N0 + 1) * (N0 + 1)) := sq_ub 67 3 38 7 v (N0 + 1) hlin (nlt 3283 1048)
        exact branch N0 r1 r2 d2 B 2 hr2 hd2 v (absw d2 hd2 _ v (Or.inl (by rw [hr2, hNi, ← hv]; show 3 * (d2 * (Int.ofNat v + Int.ofNat u)) + -(d2 * (2 * (Int.ofNat v + Int.ofNat u) + Int.ofNat u)) = _; lib_int))) hb
          (fun d1 hk => resc3 B d1 d2 _ (by rw [hk]; rfl) hd2)
      | inr hBu =>
        obtain ⟨v, hv⟩ := EisEuclid.le_dest _ _ hBu
        -- u = v + B, N = 3B + v
        have hw3 : Int.natAbs (Int.ofNat 3 * r2 + -(d2 * Int.ofNat (N0 + 1))) = v := absw d2 hd2 _ v (Or.inr (by
          rw [hr2, hNi, ← hv]; show 3 * (d2 * Int.ofNat B) + -(d2 * (2 * Int.ofNat B + (Int.ofNat v + Int.ofNat B))) = _; lib_int))
        cases Nat.lt_or_ge (67 * (v * v)) (3 * ((N0 + 1) * (N0 + 1))) with
        | inl hb => exact branch N0 r1 r2 d2 B 2 hr2 hd2 v hw3 hb (fun d1 hk => resc3 B d1 d2 _ (by rw [hk]; rfl) hd2)
        | inr hv3 =>
          have lb3 : 4 * (N0 + 1) < 19 * v := lin_lb 67 3 19 4 v (N0 + 1) hv3 (nlt 1072 10) (Nat.zero_lt_succ N0)
          cases Nat.le_total v B with
          | inl hvB =>
            obtain ⟨x, hx⟩ := EisEuclid.le_dest _ _ hvB
            have hw4 : Int.natAbs (Int.ofNat 4 * r2 + -(d2 * Int.ofNat (N0 + 1))) = x := absw d2 hd2 _ x (Or.inl (by
              rw [hr2, hNi, ← hv, ← hx]; show 4 * (d2 * (Int.ofNat x + Int.ofNat v)) + -(d2 * (2 * (Int.ofNat x + Int.ofNat v) + (Int.ofNat v + (Int.ofNat x + Int.ofNat v)))) = _; lib_int))
            have l4 : 4 * (4 * (N0 + 1)) < 4 * (19 * v) := Nat.mul_lt_mul_of_pos_left lb3 (Nat.zero_lt_succ 3)
            have hlin : 57 * x < 3 * (N0 + 1) := lt_cancel _ _ (16 * (N0 + 1)) (by
              calc 57 * x + 16 * (N0 + 1) = 57 * x + 4 * (4 * (N0 + 1)) := by lib_nat
                _ < 57 * x + 4 * (19 * v) := Nat.add_lt_add_left l4 _
                _ = 3 * (N0 + 1) + 16 * (N0 + 1) := by rw [hN, ← hv, ← hx]; lib_nat)
            exact branch N0 r1 r2 d2 B 3 hr2 hd2 x hw4 (sq_ub 67 3 57 3 x (N0 + 1) hlin (nlt 603 9143))
              (fun d1 hk => resc4 B d1 d2 _ (by rw [hk]; rfl) hd2)
          | inr hBv =>
            obtain ⟨x, hx⟩ := EisEuclid.le_dest _ _ hBv
            have hw4 : Int.natAbs (Int.ofNat 4 * r2 + -(d2 * Int.ofNat (N0 + 1))) = x := absw d2 hd2 _ x (Or.inr (by
              rw [hr2, hNi, ← hv, ← hx]; show 4 * (d2 * Int.ofNat B) + -(d2 * (2 * Int.ofNat B + ((Int.ofNat x + Int.ofNat B) + Int.ofNat B))) = _; lib_int))
            have l4 : 4 * (4 * (N0 + 1)) < 4 * (19 * B) := Nat.mul_lt_mul_of_pos_left lb1 (Nat.zero_lt_succ 3)
            have hlin : 19 * x < 3 * (N0 + 1) := lt_cancel _ _ (16 * (N0 + 1)) (by
              calc 19 * x + 16 * (N0 + 1) = 19 * x + 4 * (4 * (N0 + 1)) := by lib_nat
                _ < 19 * x + 4 * (19 * B) := Nat.add_lt_add_left l4 _
                _ = 3 * (N0 + 1) + 16 * (N0 + 1) := by rw [hN, ← hv, ← hx]; lib_nat)
            exact branch N0 r1 r2 d2 B 3 hr2 hd2 x hw4 (sq_ub 67 3 19 3 x (N0 + 1) hlin (nlt 603 479))
              (fun d1 hk => resc4 B d1 d2 _ (by rw [hk]; rfl) hd2)

end Euc67
#print axioms Euc67.nrm_pair
#print axioms Euc67.lin_lb
#print axioms Euc67.sq_ub
#print axioms Euc67.resc2
#print axioms Euc67.resc3
#print axioms Euc67.resc4
#print axioms Euc67.kcancel
#print axioms Euc67.branch
#print axioms Euc67.nlt
#print axioms Euc67.lt_cancel
#print axioms Euc67.absw
#print axioms Euc67.dh67_r
