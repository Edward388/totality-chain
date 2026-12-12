/-
  lang/DH43 — T48/T50: **the Dedekind–Hasse step in ℤ[(1 + √−43)/2]** (not norm-Euclidean): from a two-step remainder r
  (|2r₁ + r₂|, 2|r₂| ≤ N) there are s and e with N(sr − eN) < N², and sr − eN = 0 only for s = 1:
  s = 1 if 4N(r) < 4N²; else (3N² ≤ 43B², B = |r₂|, 2B + u = N) s = 2 if 43u² < 3N², s = 3 otherwise (43(B − u)² < 3N²);
  zero remainders at half and third points are rescued by θ − 1, −θ, θ − 2 (half43, third43; table computed numerically).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc43
import lang.Euc19
import lang.EisPrim

namespace Euc43

open FTAChain DetChain LibInt

theorem sq_le' (T N : Nat) (h : T ≤ N) : T * T ≤ N * N := Nat.mul_le_mul h h

theorem sq_lt (n N : Nat) (h : n < N) : n * n < N * N := by
  cases Nat.lt_or_ge (n * n) (N * N) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    have : (n + 1) * (n + 1) ≤ N * N := Nat.mul_le_mul h h
    have : (2 * n + 1) + n * n ≤ 0 + n * n := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans this (Nat.le_trans h' (Nat.le_of_eq (by lib_nat))))
    exact Nat.not_succ_le_zero _ (GaussEuclid.le_cancel _ _ _ this)

theorem nrm_pair (n : Nat) : nrm (Int.ofNat n, 0) = n * n := Int.ofNat.inj (by rw [nrm_cast]; show Int.ofNat n * Int.ofNat n + Int.ofNat n * 0 + 11 * (0 * 0) = Int.ofNat n * Int.ofNat n; lib_int)

theorem zero_sq (x : Nat) (k : Nat) (h : (k + 1) * (x * x) ≤ 0) : x = 0 := by
  have h1 : (k + 1) * (x * x) = 0 := Nat.le_antisymm h (Nat.zero_le _)
  have h2 : x * x = 0 := by cases nat_mul_zero _ _ h1 with | inl e => exact Nat.noConfusion e | inr e => exact e
  cases nat_mul_zero _ _ h2 with | inl e => exact e | inr e => exact e

/-- u ≤ B (B = u + v, N = 3u + 2v): 3N² ≤ 43u² ⇒ 43v² < 3N². -/
theorem ineq43c (u v : Nat) (hu : 3 * ((3 * u + 2 * v) * (3 * u + 2 * v)) ≤ 43 * (u * u)) (hpos : 0 < 3 * u + 2 * v) :
    43 * (v * v) < 3 * ((3 * u + 2 * v) * (3 * u + 2 * v)) := by
  cases Nat.lt_or_ge (43 * (v * v)) (3 * ((3 * u + 2 * v) * (3 * u + 2 * v))) with
  | inl h => exact h
  | inr hc =>
    exfalso
    have h1 : 36 * (u * v) + 12 * (v * v) ≤ 16 * (u * u) := GaussEuclid.le_cancel _ _ (27 * (u * u)) (by
      calc 36 * (u * v) + 12 * (v * v) + 27 * (u * u) = 3 * ((3 * u + 2 * v) * (3 * u + 2 * v)) := by lib_nat
        _ ≤ 43 * (u * u) := hu
        _ = 16 * (u * u) + 27 * (u * u) := by lib_nat)
    have h2 : 27 * (u * u) + 36 * (u * v) ≤ 31 * (v * v) := GaussEuclid.le_cancel _ _ (12 * (v * v)) (by
      calc 27 * (u * u) + 36 * (u * v) + 12 * (v * v) = 3 * ((3 * u + 2 * v) * (3 * u + 2 * v)) := by lib_nat
        _ ≤ 43 * (v * v) := hc
        _ = 31 * (v * v) + 12 * (v * v) := by lib_nat)
    have u0 : u = 0 := by
      cases Nat.le_total v u with
      | inl hvu =>
        have a : 31 * (v * v) ≤ 31 * (u * v) := Nat.mul_le_mul_left 31 (Nat.le_trans (Nat.mul_le_mul_right v hvu) (Nat.le_of_eq rfl))
        have b : 27 * (u * u) + 36 * (u * v) ≤ 0 + 31 * (u * v) := Nat.le_trans h2 (Nat.le_trans a (Nat.le_of_eq (by lib_nat)))
        have c : 27 * (u * u) + 5 * (u * v) + 31 * (u * v) ≤ 0 + 31 * (u * v) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) b
        have d := GaussEuclid.le_cancel _ _ _ c
        exact zero_sq u 26 (Nat.le_trans (Nat.le_add_right _ _) d)
      | inr huv =>
        have a : 36 * (u * u) ≤ 36 * (u * v) := Nat.mul_le_mul_left 36 (Nat.mul_le_mul_left u huv)
        have b : 36 * (u * u) ≤ 16 * (u * u) := Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) h1)
        have c : 20 * (u * u) + 16 * (u * u) ≤ 0 + 16 * (u * u) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans b (Nat.le_of_eq (by lib_nat)))
        exact zero_sq u 19 (GaussEuclid.le_cancel _ _ _ c)
    subst u0
    have v0 : v = 0 := zero_sq v 11 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h1 (Nat.le_of_eq (by lib_nat))))
    subst v0; exact Nat.lt_irrefl 0 hpos

/-- B ≤ u (u = B + v, N = 3B + v): 3N² ≤ 43B² ⇒ 43v² < 3N². -/
theorem ineq43d (B v : Nat) (hB : 3 * ((3 * B + v) * (3 * B + v)) ≤ 43 * (B * B)) (hpos : 0 < 3 * B + v) :
    43 * (v * v) < 3 * ((3 * B + v) * (3 * B + v)) := by
  cases Nat.lt_or_ge (43 * (v * v)) (3 * ((3 * B + v) * (3 * B + v))) with
  | inl h => exact h
  | inr hc =>
    exfalso
    have h1 : 18 * (B * v) + 3 * (v * v) ≤ 16 * (B * B) := GaussEuclid.le_cancel _ _ (27 * (B * B)) (by
      calc 18 * (B * v) + 3 * (v * v) + 27 * (B * B) = 3 * ((3 * B + v) * (3 * B + v)) := by lib_nat
        _ ≤ 43 * (B * B) := hB
        _ = 16 * (B * B) + 27 * (B * B) := by lib_nat)
    have h2 : 27 * (B * B) + 18 * (B * v) ≤ 40 * (v * v) := GaussEuclid.le_cancel _ _ (3 * (v * v)) (by
      calc 27 * (B * B) + 18 * (B * v) + 3 * (v * v) = 3 * ((3 * B + v) * (3 * B + v)) := by lib_nat
        _ ≤ 43 * (v * v) := hc
        _ = 40 * (v * v) + 3 * (v * v) := by lib_nat)
    have B0 : B = 0 := by
      cases Nat.le_total v B with
      | inl hvB =>
        have a : 40 * (v * v) ≤ 40 * (B * v) := Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right v hvB)
        have b : 27 * (B * B) + 18 * (B * v) ≤ 0 + 40 * (B * v) := Nat.le_trans h2 (Nat.le_trans a (Nat.le_of_eq (by lib_nat)))
        have c : 27 * (B * B) + 18 * (B * v) ≤ 0 + 40 * (B * B) := Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_left 40 (Nat.mul_le_mul_left B hvB)) _)
        -- 27B² + 18Bv ≤ 40 Bv  ⇒ 27 B² ≤ 22 Bv ≤ 22 B²
        have d : 27 * (B * B) + 18 * (B * v) ≤ 22 * (B * v) + 18 * (B * v) := Nat.le_trans b (Nat.le_of_eq (by lib_nat))
        have e := GaussEuclid.le_cancel _ _ _ d
        have f : 27 * (B * B) ≤ 22 * (B * B) := Nat.le_trans e (Nat.mul_le_mul_left 22 (Nat.mul_le_mul_left B hvB))
        have g : 5 * (B * B) + 22 * (B * B) ≤ 0 + 22 * (B * B) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans f (Nat.le_of_eq (by lib_nat)))
        exact zero_sq B 4 (GaussEuclid.le_cancel _ _ _ g)
      | inr hBv =>
        have a : 18 * (B * B) ≤ 18 * (B * v) := Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left B hBv)
        have b : 18 * (B * B) ≤ 16 * (B * B) := Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ _) h1)
        have c : 2 * (B * B) + 16 * (B * B) ≤ 0 + 16 * (B * B) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans b (Nat.le_of_eq (by lib_nat)))
        exact zero_sq B 1 (GaussEuclid.le_cancel _ _ _ c)
    subst B0
    have v0 : v = 0 := zero_sq v 2 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h1 (Nat.le_of_eq (by lib_nat))))
    subst v0; exact Nat.lt_irrefl 0 hpos

theorem half43 (B : Nat) (d1 d2 N : Int) (hNB : N = 2 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1) :
    ∃ s e : Int × Int, (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (N, 0))) = (Int.ofNat B, 0) := by
  rcases GaussInt.int_even_odd d1 with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hd2 with e2 | e2
  · refine ⟨(-1, 1), (k * -1 + -6, k * 1 + 0), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((k * -1 + -6) * N + -((k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0)) = Int.ofNat B
      rw [hk, e2, hNB]; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((k * -1 + -6) * 0 + (k * 1 + 0) * N + (k * 1 + 0) * 0) = 0
      rw [hk, e2, hNB]; lib_int
  · refine ⟨(-1, 1), (k * -1 + 5, k * 1 + 0), ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((k * -1 + 5) * N + -((k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0 + (k * 1 + 0) * 0)) = Int.ofNat B
      rw [hk, e2, hNB]; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((k * -1 + 5) * 0 + (k * 1 + 0) * N + (k * 1 + 0) * 0) = 0
      rw [hk, e2, hNB]; lib_int
  · refine ⟨(0, -1), (k * 0 + 5, k * -1 + -1), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((k * 0 + 5) * N + -((k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0 + (k * -1 + -1) * 0)) = Int.ofNat B
      rw [hk, e2, hNB]; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((k * 0 + 5) * 0 + (k * -1 + -1) * N + (k * -1 + -1) * 0) = 0
      rw [hk, e2, hNB]; lib_int
  · refine ⟨(0, -1), (k * 0 + -6, k * -1 + 0), ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((k * 0 + -6) * N + -((k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0 + (k * -1 + 0) * 0)) = Int.ofNat B
      rw [hk, e2, hNB]; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((k * 0 + -6) * 0 + (k * -1 + 0) * N + (k * -1 + 0) * 0) = 0
      rw [hk, e2, hNB]; lib_int

theorem third43 (B : Nat) (d1 d2 N : Int) (hNB : N = 3 * Int.ofNat B) (hd2 : d2 = 1 ∨ d2 = -1) :
    ∃ s e : Int × Int, ∃ c : Nat, (c = 1 ∨ c = 2) ∧ (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (d1 * Int.ofNat B, d2 * Int.ofNat B)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (N, 0))) = (Int.ofNat (c * B), 0) := by
  obtain ⟨q, hq | hq | hq⟩ := EisPrim.res3 d1 <;> rcases hd2 with e2 | e2
  · refine ⟨(-1, 1), (q * -1 + -4, q * 1 + 0), 1, Or.inl rfl, ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + -4) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + -4) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-1, 1), (q * -1 + 3, q * 1 + 0), 2, Or.inr rfl, ?_⟩
    apply Prod.ext
    · show -1 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -1 + 3) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show -1 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -1 + 3) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), (q * -2 + -5, q * 1 + 0), 2, Or.inr rfl, ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -((q * -2 + -5) * N + -((q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0 + (q * 1 + 0) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -((q * -2 + -5) * 0 + (q * 1 + 0) * N + (q * 1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), (q * 0 + -4, q * -1 + 0), 1, Or.inl rfl, ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -((q * 0 + -4) * N + -((q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0 + (q * -1 + 0) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -((q * 0 + -4) * 0 + (q * -1 + 0) * N + (q * -1 + 0) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(0, -1), ((q + -1) * 0 + 3, (q + -1) * -1 + -1), 2, Or.inr rfl, ?_⟩
    apply Prod.ext
    · show 0 * (d1 * Int.ofNat B) + -(-1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -1 * (d2 * Int.ofNat B)) + -(((q + -1) * 0 + 3) * N + -(((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0 + ((q + -1) * -1 + -1) * 0)) = Int.ofNat (2 * B)
      rw [hq, e2, hNB]; show _ = 2 * Int.ofNat B; lib_int
    · show 0 * (d2 * Int.ofNat B) + -1 * (d1 * Int.ofNat B) + -1 * (d2 * Int.ofNat B) + -(((q + -1) * 0 + 3) * 0 + ((q + -1) * -1 + -1) * N + ((q + -1) * -1 + -1) * 0) = 0
      rw [hq, e2, hNB]; lib_int
  · refine ⟨(-2, 1), ((q + -1) * -2 + 2, (q + -1) * 1 + 1), 1, Or.inl rfl, ?_⟩
    apply Prod.ext
    · show -2 * (d1 * Int.ofNat B) + -(1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + 1 * (d2 * Int.ofNat B)) + -(((q + -1) * -2 + 2) * N + -(((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0 + ((q + -1) * 1 + 1) * 0)) = Int.ofNat (1 * B)
      rw [hq, e2, hNB]; show _ = 1 * Int.ofNat B; lib_int
    · show -2 * (d2 * Int.ofNat B) + 1 * (d1 * Int.ofNat B) + 1 * (d2 * Int.ofNat B) + -(((q + -1) * -2 + 2) * 0 + ((q + -1) * 1 + 1) * N + ((q + -1) * 1 + 1) * 0) = 0
      rw [hq, e2, hNB]; lib_int

theorem three_cancel (a c : Int) (h : 3 * a = 3 * c) : a = c := by
  have h0 : 3 * (a + -c) = 0 := by rw [show 3 * (a + -c) = 3 * a + -(3 * c) by lib_int, h]; lib_int
  cases int_noZD _ _ h0 with
  | inl e => exact absurd e (fun e => Nat.noConfusion (Int.ofNat.inj e))
  | inr e => calc a = (a + -c) + c := by lib_int
      _ = c := by rw [e]; show (0 : Int) + c = c; lib_int

/-- **The Dedekind–Hasse step on a remainder (d = 43).** -/
theorem dh43_r (N0 : Nat) (r1 r2 : Int) (h2 : 2 * Int.natAbs r2 ≤ N0 + 1) (ht : Int.natAbs (2 * r1 + r2) ≤ N0 + 1) :
    ∃ s e : Int × Int, nrm ((Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring43.ring43 LibInt.intR).zero → s = (Ring43.ring43 LibInt.intR).one) := by
  have h4 := four_nrm (r1, r2)
  generalize hT : Int.natAbs (2 * r1 + r2) = T at h4 ht
  generalize hB : Int.natAbs r2 = B at h4 h2
  have h4' : 4 * nrm (r1, r2) = T * T + 43 * (B * B) := h4
  cases Nat.lt_or_ge (T * T + 43 * (B * B)) (4 * ((N0 + 1) * (N0 + 1))) with
  | inl hl =>
    refine ⟨(Ring43.ring43 LibInt.intR).one, (Ring43.ring43 LibInt.intR).zero, ?_, fun _ => rfl⟩
    have e : (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (Ring43.ring43 LibInt.intR).one (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul (Ring43.ring43 LibInt.intR).zero (Int.ofNat (N0 + 1), 0))) = (r1, r2) := by lib_ring
    rw [e]
    exact nrm_lt (r1, r2) (N0 + 1) (by rw [hT, hB]; exact hl)
  | inr hg =>
    have h3 : 3 * ((N0 + 1) * (N0 + 1)) ≤ 43 * (B * B) := GaussEuclid.le_cancel _ _ ((N0 + 1) * (N0 + 1)) (by
      calc 3 * ((N0 + 1) * (N0 + 1)) + (N0 + 1) * (N0 + 1) = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat
        _ ≤ T * T + 43 * (B * B) := hg
        _ ≤ (N0 + 1) * (N0 + 1) + 43 * (B * B) := Nat.add_le_add_right (sq_le' T _ ht) _
        _ = 43 * (B * B) + (N0 + 1) * (N0 + 1) := by lib_nat)
    obtain ⟨u, hu⟩ := EisEuclid.le_dest _ _ h2
    have hN : N0 + 1 = 2 * B + u := by rw [← hu]; lib_nat
    have hNi : Int.ofNat (N0 + 1) = 2 * Int.ofNat B + Int.ofNat u := congrArg Int.ofNat hN
    have hsg : ∃ d2 : Int, (d2 = 1 ∨ d2 = -1) ∧ r2 = d2 * Int.ofNat B := by
      rcases EisEuclid.sgn r2 with e | e
      · exact ⟨1, Or.inl rfl, by rw [e, hB]; lib_int⟩
      · exact ⟨-1, Or.inr rfl, by rw [e, hB]; lib_int⟩
    obtain ⟨d2, hd2, hr2⟩ := hsg
    have hdd : d2 * d2 = 1 := by rcases hd2 with e | e <;> rw [e] <;> rfl
    have e2N : Int.ofNat (2 * N0 + 1 + 1) = 2 * Int.ofNat (N0 + 1) := by show 2 * Int.ofNat N0 + 1 + 1 = 2 * (Int.ofNat N0 + 1); lib_int
    have hBpos : ∀ c : Nat, c * B = 0 → c = 0 ∨ B = 0 := fun c h => nat_mul_zero c B h
    -- finishing a special case: remainder (cB, 0) with cB < N, B ≠ 0
    have fin : ∀ (sv ev : Int × Int) (n : Nat), n < N0 + 1 → n ≠ 0 →
        (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul sv (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul ev (Int.ofNat (N0 + 1), 0))) = (Int.ofNat n, 0) →
        ∃ s e : Int × Int, nrm ((Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
          ((Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul s (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring43.ring43 LibInt.intR).zero → s = (Ring43.ring43 LibInt.intR).one) :=
      fun sv ev n hn hn0 he => ⟨sv, ev, by rw [he, nrm_pair]; exact sq_lt n _ hn, fun h0 => by
        have : Int.ofNat n = 0 := congrArg Prod.fst (he.symm.trans h0)
        exact absurd (Int.ofNat.inj this) hn0⟩
    cases Nat.lt_or_ge (43 * (u * u)) (3 * ((N0 + 1) * (N0 + 1))) with
    | inl hu2 =>
      -- s = 2
      obtain ⟨d1, t', hrd, hb1⟩ := GaussEuclid.rnd (2 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1))) (2 * N0 + 1)
      have hrd' : 2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = t' := by
        calc 2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = 2 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1)) + -(d1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
          _ = t' := by rw [hrd, e2N]; lib_int
      have hT' : Int.natAbs t' ≤ N0 + 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hb1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
      have hu' : Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = u := by
        rw [hr2, hNi]
        rcases hd2 with e | e <;> rw [e]
        · rw [show 2 * (1 * Int.ofNat B) + -(1 * (2 * Int.ofNat B + Int.ofNat u)) = -Int.ofNat u by lib_int]; exact Int.natAbs_neg _
        · rw [show 2 * (-1 * Int.ofNat B) + -(-1 * (2 * Int.ofNat B + Int.ofNat u)) = Int.ofNat u by lib_int]; rfl
      have hexpr : (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (2, 0) (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul (d1, d2) (Int.ofNat (N0 + 1), 0))) = (2 * r1 + -(d1 * Int.ofNat (N0 + 1)), 2 * r2 + -(d2 * Int.ofNat (N0 + 1))) := by
        apply Prod.ext
        · show 2 * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) + -(d1 * Int.ofNat (N0 + 1) + -(d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0)) = 2 * r1 + -(d1 * Int.ofNat (N0 + 1)); lib_int
        · show 2 * r2 + 0 * r1 + 0 * r2 + -(d1 * 0 + d2 * Int.ofNat (N0 + 1) + d2 * 0) = 2 * r2 + -(d2 * Int.ofNat (N0 + 1)); lib_int
      by_cases hz : (2 * r1 + -(d1 * Int.ofNat (N0 + 1)), 2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = (Ring43.ring43 LibInt.intR).zero
      · have z1 : 2 * r1 + -(d1 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.fst hz
        have z2 : 2 * r2 + -(d2 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.snd hz
        have u0 : u = 0 := by rw [← hu', z2]; rfl
        have hNB : Int.ofNat (N0 + 1) = 2 * Int.ofNat B := by rw [hNi, u0]; show _ + 0 = _; lib_int
        have hr1 : r1 = d1 * Int.ofNat B := W36Mul.two_cancel_int _ _ (by
          calc 2 * r1 = 2 * r1 + -(d1 * Int.ofNat (N0 + 1)) + d1 * Int.ofNat (N0 + 1) := by lib_int
            _ = 2 * (d1 * Int.ofNat B) := by rw [z1, hNB]; lib_int)
        have hB0 : B ≠ 0 := fun e => by rw [e, u0] at hN; exact Nat.noConfusion hN
        obtain ⟨sv, ev, he⟩ := half43 B d1 d2 (Int.ofNat (N0 + 1)) hNB hd2
        rw [← hr1, ← hr2] at he
        exact fin sv ev B (by rw [hN, u0]; show B < 2 * B + 0; rw [show 2 * B + 0 = B + B by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hB0)) hB0 he
      · refine ⟨(2, 0), (d1, d2), ?_, fun h0 => absurd (hexpr.symm.trans h0) hz⟩
        rw [hexpr]
        apply nrm_lt
        show Int.natAbs (2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1)))) * Int.natAbs (2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))))
          + 43 * (Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) * Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1)))) < _
        rw [hrd', hu']
        calc Int.natAbs t' * Int.natAbs t' + 43 * (u * u) < (N0 + 1) * (N0 + 1) + 3 * ((N0 + 1) * (N0 + 1)) := Nat.add_lt_add_of_le_of_lt (sq_le' _ _ hT') hu2
          _ = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat
    | inr hu3 =>
      -- s = 3
      obtain ⟨d1, t', hrd, hb1⟩ := GaussEuclid.rnd (3 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1))) (2 * N0 + 1)
      have hrd' : 2 * (3 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (3 * r2 + -(d2 * Int.ofNat (N0 + 1))) = t' := by
        calc 2 * (3 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (3 * r2 + -(d2 * Int.ofNat (N0 + 1))) = 3 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1)) + -(d1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
          _ = t' := by rw [hrd, e2N]; lib_int
      have hT' : Int.natAbs t' ≤ N0 + 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hb1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
      -- |3 r2 − d2 N| = |B − u|
      have hw : ∃ v : Nat, Int.natAbs (3 * r2 + -(d2 * Int.ofNat (N0 + 1))) = v ∧ 43 * (v * v) < 3 * ((N0 + 1) * (N0 + 1)) := by
        cases Nat.le_total u B with
        | inl huB =>
          obtain ⟨v, hv⟩ := EisEuclid.le_dest _ _ huB
          refine ⟨v, ?_, ?_⟩
          · rw [hr2, hNi, ← show Int.ofNat (v + u) = Int.ofNat B from congrArg Int.ofNat hv]
            show Int.natAbs (3 * (d2 * (Int.ofNat v + Int.ofNat u)) + -(d2 * (2 * (Int.ofNat v + Int.ofNat u) + Int.ofNat u))) = v
            rcases hd2 with e | e <;> rw [e]
            · rw [show 3 * (1 * (Int.ofNat v + Int.ofNat u)) + -(1 * (2 * (Int.ofNat v + Int.ofNat u) + Int.ofNat u)) = Int.ofNat v by lib_int]; rfl
            · rw [show 3 * (-1 * (Int.ofNat v + Int.ofNat u)) + -(-1 * (2 * (Int.ofNat v + Int.ofNat u) + Int.ofNat u)) = -Int.ofNat v by lib_int]; exact Int.natAbs_neg _
          · rw [hN, ← hv, show 2 * (v + u) + u = 3 * u + 2 * v by lib_nat]
            exact ineq43c u v (by rw [← show 2 * (v + u) + u = 3 * u + 2 * v by lib_nat, hv, ← hN]; exact hu3) (by rw [← show 2 * (v + u) + u = 3 * u + 2 * v by lib_nat, hv, ← hN]; exact Nat.zero_lt_succ N0)
        | inr hBu =>
          obtain ⟨v, hv⟩ := EisEuclid.le_dest _ _ hBu
          refine ⟨v, ?_, ?_⟩
          · rw [hr2, hNi, ← show Int.ofNat (v + B) = Int.ofNat u from congrArg Int.ofNat hv]
            show Int.natAbs (3 * (d2 * Int.ofNat B) + -(d2 * (2 * Int.ofNat B + (Int.ofNat v + Int.ofNat B)))) = v
            rcases hd2 with e | e <;> rw [e]
            · rw [show 3 * (1 * Int.ofNat B) + -(1 * (2 * Int.ofNat B + (Int.ofNat v + Int.ofNat B))) = -Int.ofNat v by lib_int]; exact Int.natAbs_neg _
            · rw [show 3 * (-1 * Int.ofNat B) + -(-1 * (2 * Int.ofNat B + (Int.ofNat v + Int.ofNat B))) = Int.ofNat v by lib_int]; rfl
          · rw [hN, ← hv, show 2 * B + (v + B) = 3 * B + v by lib_nat]
            exact ineq43d B v (by rw [← show 2 * B + (v + B) = 3 * B + v by lib_nat, hv, ← hN]; exact h3) (by rw [← show 2 * B + (v + B) = 3 * B + v by lib_nat, hv, ← hN]; exact Nat.zero_lt_succ N0)
      obtain ⟨v, hv1, hv2⟩ := hw
      have hexpr : (Ring43.ring43 LibInt.intR).add ((Ring43.ring43 LibInt.intR).mul (3, 0) (r1, r2)) ((Ring43.ring43 LibInt.intR).neg ((Ring43.ring43 LibInt.intR).mul (d1, d2) (Int.ofNat (N0 + 1), 0))) = (3 * r1 + -(d1 * Int.ofNat (N0 + 1)), 3 * r2 + -(d2 * Int.ofNat (N0 + 1))) := by
        apply Prod.ext
        · show 3 * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) + -(d1 * Int.ofNat (N0 + 1) + -(d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0)) = 3 * r1 + -(d1 * Int.ofNat (N0 + 1)); lib_int
        · show 3 * r2 + 0 * r1 + 0 * r2 + -(d1 * 0 + d2 * Int.ofNat (N0 + 1) + d2 * 0) = 3 * r2 + -(d2 * Int.ofNat (N0 + 1)); lib_int
      by_cases hz : (3 * r1 + -(d1 * Int.ofNat (N0 + 1)), 3 * r2 + -(d2 * Int.ofNat (N0 + 1))) = (Ring43.ring43 LibInt.intR).zero
      · have z1 : 3 * r1 + -(d1 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.fst hz
        have z2 : 3 * r2 + -(d2 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.snd hz
        -- N = 3B, r1 = d1 B
        have hN3 : Int.ofNat (N0 + 1) = 3 * Int.ofNat B := by
          calc Int.ofNat (N0 + 1) = d2 * d2 * Int.ofNat (N0 + 1) := by rw [hdd]; lib_int
            _ = d2 * (3 * r2) := by rw [show 3 * r2 = d2 * Int.ofNat (N0 + 1) by rw [show 3 * r2 = 3 * r2 + -(d2 * Int.ofNat (N0 + 1)) + d2 * Int.ofNat (N0 + 1) by lib_int, z2]; lib_int]; lib_int
            _ = 3 * Int.ofNat B := by rw [hr2, show d2 * (3 * (d2 * Int.ofNat B)) = 3 * (d2 * d2) * Int.ofNat B by lib_int, hdd]; lib_int
        have hr1 : r1 = d1 * Int.ofNat B := three_cancel _ _ (by
          calc 3 * r1 = 3 * r1 + -(d1 * Int.ofNat (N0 + 1)) + d1 * Int.ofNat (N0 + 1) := by lib_int
            _ = 3 * (d1 * Int.ofNat B) := by rw [z1, hN3]; lib_int)
        have hB0 : B ≠ 0 := fun e => by
          have : Int.ofNat (N0 + 1) = 0 := by rw [hN3, e]; rfl
          exact Nat.noConfusion (Int.ofNat.inj this)
        have hN3n : N0 + 1 = 3 * B := Int.ofNat.inj (hN3.trans (by rfl))
        obtain ⟨sv, ev, c, hc, he⟩ := third43 B d1 d2 (Int.ofNat (N0 + 1)) hN3 hd2
        rw [← hr1, ← hr2] at he
        refine fin sv ev (c * B) ?_ ?_ he
        · rw [hN3n]; rcases hc with e | e <;> rw [e]
          · rw [show 3 * B = 1 * B + (B + B) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hB0) (Nat.le_add_right _ _))
          · rw [show 3 * B = 2 * B + B by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hB0)
        · intro e0; rcases hBpos c e0 with e | e
          · rcases hc with h | h <;> rw [h] at e <;> exact Nat.noConfusion e
          · exact hB0 e
      · refine ⟨(3, 0), (d1, d2), ?_, fun h0 => absurd (hexpr.symm.trans h0) hz⟩
        rw [hexpr]
        apply nrm_lt
        show Int.natAbs (2 * (3 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (3 * r2 + -(d2 * Int.ofNat (N0 + 1)))) * Int.natAbs (2 * (3 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (3 * r2 + -(d2 * Int.ofNat (N0 + 1))))
          + 43 * (Int.natAbs (3 * r2 + -(d2 * Int.ofNat (N0 + 1))) * Int.natAbs (3 * r2 + -(d2 * Int.ofNat (N0 + 1)))) < _
        rw [hrd', hv1]
        calc Int.natAbs t' * Int.natAbs t' + 43 * (v * v) < (N0 + 1) * (N0 + 1) + 3 * ((N0 + 1) * (N0 + 1)) := Nat.add_lt_add_of_le_of_lt (sq_le' _ _ hT') hv2
          _ = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat

end Euc43

#print axioms Euc43.sq_le'
#print axioms Euc43.sq_lt
#print axioms Euc43.nrm_pair
#print axioms Euc43.zero_sq
#print axioms Euc43.ineq43c
#print axioms Euc43.ineq43d
#print axioms Euc43.half43
#print axioms Euc43.third43
#print axioms Euc43.three_cancel
#print axioms Euc43.dh43_r
