/-
  lang/DH163 — T48/T50: **the Dedekind–Hasse step in ℤ[(1 + √−163)/2]**.  From a two-step remainder r (|r₂| = B, 2B ≤ N) a
  multiplier k ∈ {1, …, 7} with |kB − mN| small is found by a case tree on B/N (generated; each split |kB − mN|² · 163 < 3N² or a
  new linear bound on B/N, leaves closed by `contra`), and the exact points B/N = m/k are rescued by a table (resc_gen: if
  k r = (d₁, ±m) N then N(s r − e N) · k² = N² · N(s (d₁, ±m) − k e)).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat; concrete norms by rfl), no axioms.
-/
import lang.Euc163
import lang.DH67

namespace Euc163

open FTAChain DetChain LibInt

theorem nrm_mulD (x y : Int × Int) : nrm ((Ring163.ring163 LibInt.intR).mul x y) = nrm x * nrm y :=
  Int.ofNat.inj (by rw [nrm_cast, en_mul, ← nrm_cast x, ← nrm_cast y]; rfl)

theorem nrm_scal (k : Nat) : nrm (Int.ofNat k, 0) = k * k := Int.ofNat.inj (by
  rw [nrm_cast]; show Int.ofNat k * Int.ofNat k + Int.ofNat k * 0 + 41 * (0 * 0) = Int.ofNat k * Int.ofNat k; lib_int)

/-- Natural residues by induction: n = K q + c with c < K. -/
theorem natRes (K : Nat) (hK : 0 < K) : ∀ n : Nat, ∃ q c : Nat, c < K ∧ n = K * q + c
  | 0 => ⟨0, 0, hK, by lib_nat⟩
  | n + 1 => by
    obtain ⟨q, c, hc, hn⟩ := natRes K hK n
    cases Nat.lt_or_ge (c + 1) K with
    | inl h => exact ⟨q, c + 1, h, by rw [hn]; lib_nat⟩
    | inr h =>
      have e : c + 1 = K := Nat.le_antisymm hc h
      exact ⟨q + 1, 0, hK, by rw [hn, show K * q + c + 1 = K * q + (c + 1) by lib_nat, e]; lib_nat⟩

/-- Residues: x = K q + c with 0 ≤ c < K. -/
theorem resN (K : Nat) (hK : 0 < K) (x : Int) : ∃ q : Int, ∃ c : Nat, c < K ∧ x = Int.ofNat K * q + Int.ofNat c := by
  cases x with
  | ofNat n =>
    obtain ⟨q, c, hc, hn⟩ := natRes K hK n
    exact ⟨Int.ofNat q, c, hc, by rw [hn]; rfl⟩
  | negSucc n =>
    obtain ⟨q, r, hr, hn⟩ := natRes K hK n
    obtain ⟨c, hc⟩ := EisEuclid.le_dest _ _ hr
    have hn' : Int.ofNat n = Int.ofNat K * Int.ofNat q + Int.ofNat r := congrArg Int.ofNat hn
    have hc' : Int.ofNat c + (Int.ofNat r + 1) = Int.ofNat K := congrArg Int.ofNat hc
    refine ⟨-Int.ofNat q + -1, c, Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right c _)) (Nat.le_of_eq hc), ?_⟩
    show -(Int.ofNat n + 1) = _
    rw [hn', ← hc']; lib_int

/-- The exact points: k r = (d₁, e₂) N and N(s (d₁, e₂) − k e) = n ∈ (0, k²) give a remainder of norm < N², nonzero. -/
theorem resc_gen (K N0 : Nat) (r1 r2 d1 e2 : Int) (h1 : Int.ofNat K * r1 = d1 * Int.ofNat (N0 + 1)) (h2 : Int.ofNat K * r2 = e2 * Int.ofNat (N0 + 1))
    (s e : Int × Int) (n : Nat) (hn : nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, e2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) e))) = n)
    (hn0 : 0 < n) (hnk : n < K * K) :
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) ≠ (Ring163.ring163 LibInt.intR).zero := by
  have hKr : (Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) (r1, r2) = (Ring163.ring163 LibInt.intR).mul (Int.ofNat (N0 + 1), 0) (d1, e2) := by
    apply Prod.ext
    · show Int.ofNat K * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) = Int.ofNat (N0 + 1) * d1 + -(0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2 + 0 * e2)
      rw [h1]; lib_int
    · show Int.ofNat K * r2 + 0 * r1 + 0 * r2 = Int.ofNat (N0 + 1) * e2 + 0 * d1 + 0 * e2
      rw [h2]; lib_int
  have hid : (Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) =
      (Ring163.ring163 LibInt.intR).mul (Int.ofNat (N0 + 1), 0) ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, e2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) e))) := by
    calc _ = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) (r1, r2))) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (N0 + 1), 0) ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) e))) := by lib_ring
      _ = _ := by rw [hKr]; lib_ring
  have hnn := congrArg nrm hid
  rw [nrm_mulD, nrm_mulD, nrm_scal, nrm_scal, hn] at hnn
  have hM : 0 < (N0 + 1) * (N0 + 1) := Nat.mul_pos (Nat.zero_lt_succ N0) (Nat.zero_lt_succ N0)
  refine ⟨?_, fun h0 => ?_⟩
  · cases Nat.lt_or_ge (nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))))) ((N0 + 1) * (N0 + 1)) with
    | inl h => exact h
    | inr h =>
      exfalso
      have a1 : K * K * ((N0 + 1) * (N0 + 1)) ≤ (N0 + 1) * (N0 + 1) * n := Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq hnn)
      have a2 : (N0 + 1) * (N0 + 1) * n < (N0 + 1) * (N0 + 1) * (K * K) := Nat.mul_lt_mul_of_pos_left hnk hM
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt a1 (Nat.lt_of_lt_of_le a2 (Nat.le_of_eq (by lib_nat))))
  · rw [h0] at hnn
    have z : (N0 + 1) * (N0 + 1) * n = 0 := hnn.symm.trans (Nat.mul_zero _)
    cases nat_mul_zero _ _ z with
    | inl e => exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hM (Nat.le_of_eq e))
    | inr e => exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hn0 (Nat.le_of_eq e))

theorem shift (K : Nat) (q c e2 : Int) (s e0 : Int × Int) :
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (Int.ofNat K * q + c, e2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (q, 0)) e0)))) =
      nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (c, e2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) e0))) := by
  have hp : (Int.ofNat K * q + c, e2) = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (Int.ofNat K, 0) (q, 0)) (c, e2) := by
    apply Prod.ext
    · show Int.ofNat K * q + c = Int.ofNat K * q + -(0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) + c
      lib_int
    · show e2 = Int.ofNat K * 0 + 0 * q + 0 * 0 + e2
      lib_int
  rw [hp]
  exact congrArg nrm (by lib_ring)

/-- One branch: multiplier k + 1 with |(k+1) r₂ − d₂N| = w, 163w² < 3N² (d₂ = ±m; exact points rescued by the table). -/
theorem branchG (N0 : Nat) (r1 r2 d2 : Int) (k : Nat)
    (w : Nat) (hw : Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = w) (hb : 163 * (w * w) < 3 * ((N0 + 1) * (N0 + 1)))
    (resc : ∀ d1 : Int, ∃ s e : Int × Int, ∃ n : Nat, nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (k + 1), 0) e))) = n ∧ 0 < n ∧ n < (k + 1) * (k + 1)) :
    ∃ s e : Int × Int, nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring163.ring163 LibInt.intR).zero → s = (Ring163.ring163 LibInt.intR).one) := by
  have e2N : Int.ofNat (2 * N0 + 1 + 1) = 2 * Int.ofNat (N0 + 1) := by show 2 * Int.ofNat N0 + 1 + 1 = 2 * (Int.ofNat N0 + 1); lib_int
  obtain ⟨d1, t', hrd, hb1⟩ := GaussEuclid.rnd (Int.ofNat (k + 1) * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1))) (2 * N0 + 1)
  have hrd' : 2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = t' := by
    calc 2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = Int.ofNat (k + 1) * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1)) + -(d1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
      _ = t' := by rw [hrd, e2N]; lib_int
  have hT' : Int.natAbs t' ≤ N0 + 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hb1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
  have hexpr : (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (k + 1), 0) (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (d1, d2) (Int.ofNat (N0 + 1), 0))) = (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)), Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) := by
    apply Prod.ext
    · show Int.ofNat (k + 1) * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) + -(d1 * Int.ofNat (N0 + 1) + -(d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0)) = Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)); lib_int
    · show Int.ofNat (k + 1) * r2 + 0 * r1 + 0 * r2 + -(d1 * 0 + d2 * Int.ofNat (N0 + 1) + d2 * 0) = Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)); lib_int
  by_cases hz : (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)), Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) = (Ring163.ring163 LibInt.intR).zero
  · have z1 : Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.fst hz
    have z2 : Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)) = 0 := congrArg Prod.snd hz
    have h1 : Int.ofNat (k + 1) * r1 = d1 * Int.ofNat (N0 + 1) := by
      rw [show Int.ofNat (k + 1) * r1 = Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1)) + d1 * Int.ofNat (N0 + 1) by lib_int, z1]; lib_int
    have h2' : Int.ofNat (k + 1) * r2 = d2 * Int.ofNat (N0 + 1) := by
      rw [show Int.ofNat (k + 1) * r2 = Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)) + d2 * Int.ofNat (N0 + 1) by lib_int, z2]; lib_int
    obtain ⟨sv, ev, n, hn, hn0, hnk⟩ := resc d1
    obtain ⟨hlt, hne⟩ := resc_gen (k + 1) N0 r1 r2 d1 d2 h1 h2' sv ev n hn hn0 hnk
    exact ⟨sv, ev, hlt, fun h0 => absurd h0 hne⟩
  · refine ⟨(Int.ofNat (k + 1), 0), (d1, d2), ?_, fun h0 => absurd (hexpr.symm.trans h0) hz⟩
    rw [hexpr]
    apply nrm_lt
    show Int.natAbs (2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)))) * Int.natAbs (2 * (Int.ofNat (k + 1) * r1 + -(d1 * Int.ofNat (N0 + 1))) + (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))))
      + 163 * (Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1))) * Int.natAbs (Int.ofNat (k + 1) * r2 + -(d2 * Int.ofNat (N0 + 1)))) < _
    rw [hrd', hw]
    calc Int.natAbs t' * Int.natAbs t' + 163 * (w * w) < (N0 + 1) * (N0 + 1) + 3 * ((N0 + 1) * (N0 + 1)) := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul hT' hT') hb
      _ = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat


theorem lb_from (k m p q X B N : Nat) (hX : X + m * N = k * B) (h : q * N < p * X) : (p * m + q) * N < (p * k) * B := by
  have e : (p * k) * B = p * X + p * m * N := by rw [show (p * k) * B = p * (k * B) by lib_nat, ← hX]; lib_nat
  rw [e, show (p * m + q) * N = q * N + p * m * N by lib_nat]
  exact Nat.add_lt_add_right h _

theorem ub_from (k m p q X B N C : Nat) (hX : X + k * B = m * N) (h : q * N < p * X) (hC : C + q = p * m) : (p * k) * B < C * N := by
  apply Euc67.lt_cancel _ _ (q * N)
  calc (p * k) * B + q * N < (p * k) * B + p * X := Nat.add_lt_add_left h _
    _ = p * (m * N) := by rw [← hX]; lib_nat
    _ = C * N + q * N := by rw [show p * (m * N) = (p * m) * N by lib_nat, ← hC]; lib_nat

theorem contra (a b c d N B : Nat) (h1 : a * N < b * B) (h2 : c * B ≤ d * N) (hc : 0 < c) (h : b * d ≤ c * a) : False := by
  have s1 : c * (a * N) < c * (b * B) := Nat.mul_lt_mul_of_pos_left h1 hc
  have s2 : b * (c * B) ≤ b * (d * N) := Nat.mul_le_mul_left b h2
  have s3 : (b * d) * N ≤ (c * a) * N := Nat.mul_le_mul_right N h
  have : c * (a * N) < c * (a * N) :=
    Nat.lt_of_lt_of_le s1 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s2 (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s3 (Nat.le_of_eq (by lib_nat))))))
  exact Nat.lt_irrefl _ this

theorem wpos (k m X B N0 : Nat) (d2 : Int) (hX : X + m * (N0 + 1) = k * B) :
    Int.ofNat k * (d2 * Int.ofNat B) + -(d2 * Int.ofNat m * Int.ofNat (N0 + 1)) = d2 * Int.ofNat X := by
  have h : Int.ofNat X + Int.ofNat m * Int.ofNat (N0 + 1) = Int.ofNat k * Int.ofNat B := congrArg Int.ofNat hX
  calc Int.ofNat k * (d2 * Int.ofNat B) + -(d2 * Int.ofNat m * Int.ofNat (N0 + 1)) = d2 * (Int.ofNat k * Int.ofNat B) + -(d2 * (Int.ofNat m * Int.ofNat (N0 + 1))) := by lib_int
    _ = d2 * Int.ofNat X := by rw [← h]; lib_int

theorem wneg (k m X B N0 : Nat) (d2 : Int) (hX : X + k * B = m * (N0 + 1)) :
    Int.ofNat k * (d2 * Int.ofNat B) + -(d2 * Int.ofNat m * Int.ofNat (N0 + 1)) = -(d2 * Int.ofNat X) := by
  have h : Int.ofNat X + Int.ofNat k * Int.ofNat B = Int.ofNat m * Int.ofNat (N0 + 1) := congrArg Int.ofNat hX
  calc Int.ofNat k * (d2 * Int.ofNat B) + -(d2 * Int.ofNat m * Int.ofNat (N0 + 1)) = d2 * (Int.ofNat k * Int.ofNat B) + -(d2 * (Int.ofNat m * Int.ofNat (N0 + 1))) := by lib_int
    _ = -(d2 * Int.ofNat X) := by rw [← h]; lib_int

theorem rs2_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (1 + 1), 0) e))) = n ∧ 0 < n ∧ n < (1 + 1) * (1 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (1 + 1) (Nat.zero_lt_succ 1) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-21), 0), 1, (shift (1 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 1) ((-21), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (20, (-1)), 1, (shift (1 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) (0, (-1)) (20, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (20, 0), 1, (shift (1 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 1) (20, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-21), 0), 1, (shift (1 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) (0, (-1)) ((-21), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs3_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (2 + 1), 0) e))) = n ∧ 0 < n ∧ n < (2 + 1) * (2 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (2 + 1) (Nat.zero_lt_succ 2) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-14), 0), 1, (shift (2 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 1) ((-14), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (13, (-1)), 1, (shift (2 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) ((-1), (-1)) (13, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (14, (-1)), 1, (shift (2 + 1) q (Int.ofNat 2) (1 * Int.ofNat 1) (0, (-1)) (14, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 3, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (14, 0), 1, (shift (2 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 1) (14, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-14), 0), 1, (shift (2 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) (0, (-1)) ((-14), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-14), 0), 1, (shift (2 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 1) ((-1), (-1)) ((-14), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 3, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs5_2 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (4 + 1), 0) e))) = n ∧ 0 < n ∧ n < (4 + 1) * (4 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (4 + 1) (Nat.zero_lt_succ 4) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-16), 0), 4, (shift (4 + 1) q (Int.ofNat 0) (1 * Int.ofNat 2) ((-1), 1) ((-16), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (16, (-1)), 1, (shift (4 + 1) q (Int.ofNat 1) (1 * Int.ofNat 2) ((-1), (-1)) (16, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) ((-17), 0), 1, (shift (4 + 1) q (Int.ofNat 2) (1 * Int.ofNat 2) ((-2), 1) ((-17), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (16, (-1)), 4, (shift (4 + 1) q (Int.ofNat 3) (1 * Int.ofNat 2) (0, (-1)) (16, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) (15, (-2)), 1, (shift (4 + 1) q (Int.ofNat 4) (1 * Int.ofNat 2) ((-2), (-1)) (15, (-2))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (16, 0), 4, (shift (4 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 2) ((-1), 1) (16, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) ((-17), 1), 1, (shift (4 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 2) ((-2), (-1)) ((-17), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-16), 0), 4, (shift (4 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 2) (0, (-1)) ((-16), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) (15, 1), 1, (shift (4 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 2) ((-2), 1) (15, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-17), 0), 1, (shift (4 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 2) ((-1), (-1)) ((-17), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs7_3 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 3)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (6 + 1), 0) e))) = n ∧ 0 < n ∧ n < (6 + 1) * (6 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (6 + 1) (Nat.zero_lt_succ 6) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) (0, (-1)), 41, (shift (6 + 1) q (Int.ofNat 0) (1 * Int.ofNat 3) ((-2), 0) (0, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) (0, (-1)), 43, (shift (6 + 1) q (Int.ofNat 1) (1 * Int.ofNat 3) ((-2), 0) (0, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (17, (-1)), 43, (shift (6 + 1) q (Int.ofNat 2) (1 * Int.ofNat 3) ((-1), (-1)) (17, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), (-1)), 43, (shift (6 + 1) q (Int.ofNat 3) (1 * Int.ofNat 3) ((-2), 0) ((-1), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), (-1)), 41, (shift (6 + 1) q (Int.ofNat 4) (1 * Int.ofNat 3) ((-2), 0) ((-1), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), (-1)), 47, (shift (6 + 1) q (Int.ofNat 5) (1 * Int.ofNat 3) ((-2), 0) ((-1), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-2), (-1)), 47, (shift (6 + 1) q (Int.ofNat 6) (1 * Int.ofNat 3) ((-2), 0) ((-2), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) (0, 1), 41, (shift (6 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 3) ((-2), 0) (0, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) (0, 1), 47, (shift (6 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 3) ((-2), 0) (0, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), 1), 47, (shift (6 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 3) ((-2), 0) ((-1), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), 1), 41, (shift (6 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 3) ((-2), 0) ((-1), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-1), 1), 43, (shift (6 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 3) ((-2), 0) ((-1), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-18), 0), 43, (shift (6 + 1) q (Int.ofNat 5) (-1 * Int.ofNat 3) ((-1), (-1)) ((-18), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨((-2), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 0) (q, 0)) ((-2), 1), 43, (shift (6 + 1) q (Int.ofNat 6) (-1 * Int.ofNat 3) ((-2), 0) ((-2), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs4_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (3 + 1), 0) e))) = n ∧ 0 < n ∧ n < (3 + 1) * (3 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (3 + 1) (Nat.zero_lt_succ 3) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-10), 0), 1, (shift (3 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 1) ((-10), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) ((-11), 0), 1, (shift (3 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) ((-2), 1) ((-11), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (10, (-1)), 1, (shift (3 + 1) q (Int.ofNat 2) (1 * Int.ofNat 1) ((-1), (-1)) (10, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (10, (-1)), 1, (shift (3 + 1) q (Int.ofNat 3) (1 * Int.ofNat 1) (0, (-1)) (10, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 4, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (10, 0), 1, (shift (3 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 1) (10, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-10), 0), 1, (shift (3 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) (0, (-1)) ((-10), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-11), 0), 1, (shift (3 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 1) ((-1), (-1)) ((-11), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) (9, 1), 1, (shift (3 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 1) ((-2), 1) (9, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 4, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs7_2 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (6 + 1), 0) e))) = n ∧ 0 < n ∧ n < (6 + 1) * (6 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (6 + 1) (Nat.zero_lt_succ 6) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) (0, (-1)), 41, (shift (6 + 1) q (Int.ofNat 0) (1 * Int.ofNat 2) ((-3), 0) (0, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) (0, (-1)), 47, (shift (6 + 1) q (Int.ofNat 1) (1 * Int.ofNat 2) ((-3), 0) (0, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-1), (-1)), 43, (shift (6 + 1) q (Int.ofNat 2) (1 * Int.ofNat 2) ((-3), 0) ((-1), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-1), (-1)), 43, (shift (6 + 1) q (Int.ofNat 3) (1 * Int.ofNat 2) ((-3), 0) ((-1), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-2), (-1)), 47, (shift (6 + 1) q (Int.ofNat 4) (1 * Int.ofNat 2) ((-3), 0) ((-2), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-2), (-1)), 41, (shift (6 + 1) q (Int.ofNat 5) (1 * Int.ofNat 2) ((-3), 0) ((-2), (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (12, (-1)), 47, (shift (6 + 1) q (Int.ofNat 6) (1 * Int.ofNat 2) (0, (-1)) (12, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) (0, 1), 41, (shift (6 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 2) ((-3), 0) (0, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-12), 0), 47, (shift (6 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 2) (0, (-1)) ((-12), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-1), 1), 41, (shift (6 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 2) ((-3), 0) ((-1), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-1), 1), 47, (shift (6 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 2) ((-3), 0) ((-1), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-2), 1), 43, (shift (6 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 2) ((-3), 0) ((-2), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-2), 1), 43, (shift (6 + 1) q (Int.ofNat 5) (-1 * Int.ofNat 2) ((-3), 0) ((-2), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨((-3), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 0) (q, 0)) ((-3), 1), 47, (shift (6 + 1) q (Int.ofNat 6) (-1 * Int.ofNat 2) ((-3), 0) ((-3), 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs5_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (4 + 1), 0) e))) = n ∧ 0 < n ∧ n < (4 + 1) * (4 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (4 + 1) (Nat.zero_lt_succ 4) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-8), 0), 1, (shift (4 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 1) ((-8), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) ((-9), 0), 4, (shift (4 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) ((-2), 1) ((-9), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) (7, (-1)), 4, (shift (4 + 1) q (Int.ofNat 2) (1 * Int.ofNat 1) ((-2), (-1)) (7, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (8, (-1)), 4, (shift (4 + 1) q (Int.ofNat 3) (1 * Int.ofNat 1) ((-1), (-1)) (8, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (8, (-1)), 1, (shift (4 + 1) q (Int.ofNat 4) (1 * Int.ofNat 1) (0, (-1)) (8, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (8, 0), 1, (shift (4 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 1) (8, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-8), 0), 1, (shift (4 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) (0, (-1)) ((-8), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-9), 0), 4, (shift (4 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 1) ((-1), (-1)) ((-9), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) ((-9), 0), 4, (shift (4 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 1) ((-2), (-1)) ((-9), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) (7, 1), 4, (shift (4 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 1) ((-2), 1) (7, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs6_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (5 + 1), 0) e))) = n ∧ 0 < n ∧ n < (5 + 1) * (5 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (5 + 1) (Nat.zero_lt_succ 5) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) ((-7), 0), 1, (shift (5 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 1) ((-7), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) ((-7), 0), 1, (shift (5 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) ((-2), 1) ((-7), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-3), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 1) (q, 0)) ((-8), 0), 1, (shift (5 + 1) q (Int.ofNat 2) (1 * Int.ofNat 1) ((-3), 1) ((-8), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) (6, (-1)), 1, (shift (5 + 1) q (Int.ofNat 3) (1 * Int.ofNat 1) ((-2), (-1)) (6, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) (6, (-1)), 1, (shift (5 + 1) q (Int.ofNat 4) (1 * Int.ofNat 1) ((-1), (-1)) (6, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) (7, (-1)), 1, (shift (5 + 1) q (Int.ofNat 5) (1 * Int.ofNat 1) (0, (-1)) (7, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 1) (q, 0)) (7, 0), 1, (shift (5 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 1) (7, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨(0, (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (0, (-1)) (q, 0)) ((-7), 0), 1, (shift (5 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) (0, (-1)) ((-7), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), (-1)) (q, 0)) ((-7), 0), 1, (shift (5 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 1) ((-1), (-1)) ((-7), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) ((-8), 0), 1, (shift (5 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 1) ((-2), (-1)) ((-8), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-3), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-3), 1) (q, 0)) (5, 1), 1, (shift (5 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 1) ((-3), 1) (5, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-2), 1), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), 1) (q, 0)) (5, 1), 1, (shift (5 + 1) q (Int.ofNat 5) (-1 * Int.ofNat 1) ((-2), 1) (5, 1)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 6, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

theorem rs7_1 (d2 : Int) (hd2 : d2 = 1 ∨ d2 = -1) (d1 : Int) : ∃ s e : Int × Int, ∃ n : Nat,
    nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (d1, d2 * Int.ofNat 1)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Int.ofNat (6 + 1), 0) e))) = n ∧ 0 < n ∧ n < (6 + 1) * (6 + 1) := by
  obtain ⟨q, c, hc, hd⟩ := resN (6 + 1) (Nat.zero_lt_succ 6) d1
  rw [hd]
  rcases hd2 with e | e <;> rw [e]
  · match c, hc with
    | 0, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 41, (shift (6 + 1) q (Int.ofNat 0) (1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 43, (shift (6 + 1) q (Int.ofNat 1) (1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 47, (shift (6 + 1) q (Int.ofNat 2) (1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) (5, (-1)), 41, (shift (6 + 1) q (Int.ofNat 3) (1 * Int.ofNat 1) ((-2), (-1)) (5, (-1))).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) ((-1), 0), 47, (shift (6 + 1) q (Int.ofNat 4) (1 * Int.ofNat 1) ((-1), 0) ((-1), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) ((-1), 0), 43, (shift (6 + 1) q (Int.ofNat 5) (1 * Int.ofNat 1) ((-1), 0) ((-1), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) ((-1), 0), 41, (shift (6 + 1) q (Int.ofNat 6) (1 * Int.ofNat 1) ((-1), 0) ((-1), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))
  · match c, hc with
    | 0, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 41, (shift (6 + 1) q (Int.ofNat 0) (-1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 1, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 41, (shift (6 + 1) q (Int.ofNat 1) (-1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 2, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 43, (shift (6 + 1) q (Int.ofNat 2) (-1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 3, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) (0, 0), 47, (shift (6 + 1) q (Int.ofNat 3) (-1 * Int.ofNat 1) ((-1), 0) (0, 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 4, _ => exact ⟨((-2), (-1)), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-2), (-1)) (q, 0)) ((-7), 0), 41, (shift (6 + 1) q (Int.ofNat 4) (-1 * Int.ofNat 1) ((-2), (-1)) ((-7), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 5, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) ((-1), 0), 47, (shift (6 + 1) q (Int.ofNat 5) (-1 * Int.ofNat 1) ((-1), 0) ((-1), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | 6, _ => exact ⟨((-1), 0), (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul ((-1), 0) (q, 0)) ((-1), 0), 43, (shift (6 + 1) q (Int.ofNat 6) (-1 * Int.ofNat 1) ((-1), 0) ((-1), 0)).trans rfl, (Nat.le_of_ble_eq_true rfl), (Nat.le_of_ble_eq_true rfl)⟩
    | _ + 7, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left _ _))

set_option maxHeartbeats 0 in
/-- **The Dedekind–Hasse step on a remainder (d = 163).** -/
theorem dh163_r (N0 : Nat) (r1 r2 : Int) (h2 : 2 * Int.natAbs r2 ≤ N0 + 1) (ht : Int.natAbs (2 * r1 + r2) ≤ N0 + 1) :
    ∃ s e : Int × Int, nrm ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul s (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring163.ring163 LibInt.intR).zero → s = (Ring163.ring163 LibInt.intR).one) := by
  have h4 := four_nrm (r1, r2)
  generalize hT : Int.natAbs (2 * r1 + r2) = T at h4 ht
  generalize hB : Int.natAbs r2 = B at h4 h2
  have h4' : 4 * nrm (r1, r2) = T * T + 163 * (B * B) := h4
  cases Nat.lt_or_ge (T * T + 163 * (B * B)) (4 * ((N0 + 1) * (N0 + 1))) with
  | inl hl =>
    refine ⟨(Ring163.ring163 LibInt.intR).one, (Ring163.ring163 LibInt.intR).zero, ?_, fun _ => rfl⟩
    have e : (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (Ring163.ring163 LibInt.intR).one (r1, r2)) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (Ring163.ring163 LibInt.intR).zero (Int.ofNat (N0 + 1), 0))) = (r1, r2) := by lib_ring
    rw [e]
    exact nrm_lt (r1, r2) (N0 + 1) (by rw [hT, hB]; exact hl)
  | inr hg =>
    have h3 : 3 * ((N0 + 1) * (N0 + 1)) ≤ 163 * (B * B) := GaussEuclid.le_cancel _ _ ((N0 + 1) * (N0 + 1)) (by
      calc 3 * ((N0 + 1) * (N0 + 1)) + (N0 + 1) * (N0 + 1) = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat
        _ ≤ T * T + 163 * (B * B) := hg
        _ ≤ (N0 + 1) * (N0 + 1) + 163 * (B * B) := Nat.add_le_add_right (Nat.mul_le_mul ht ht) _
        _ = 163 * (B * B) + (N0 + 1) * (N0 + 1) := by lib_nat)
    have lb0 : 5 * (N0 + 1) < 37 * B := Euc67.lin_lb 163 3 37 5 B (N0 + 1) h3 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)
    have ub0 : 2 * B ≤ 1 * (N0 + 1) := Nat.le_trans h2 (Nat.le_of_eq (by lib_nat))
    have hsg : ∃ d2 : Int, (d2 = 1 ∨ d2 = -1) ∧ r2 = d2 * Int.ofNat B := by
      rcases EisEuclid.sgn r2 with e | e
      · exact ⟨1, Or.inl rfl, by rw [e, hB]; lib_int⟩
      · exact ⟨-1, Or.inr rfl, by rw [e, hB]; lib_int⟩
    obtain ⟨d2, hd2, hr2⟩ := hsg
    cases Nat.le_total (1 * (N0 + 1)) (2 * B) with
    | inl hge1 =>
      obtain ⟨X1, hX1⟩ := EisEuclid.le_dest _ _ hge1
      have hw1 : Int.natAbs (Int.ofNat (1 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X1 := Euc67.absw d2 hd2 _ X1 (Or.inl (by rw [hr2]; exact wpos (1 + 1) 1 X1 B N0 d2 hX1))
      cases Nat.lt_or_ge (163 * (X1 * X1)) (3 * ((N0 + 1) * (N0 + 1))) with
      | inl hb1 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 1 X1 hw1 hb1 (rs2_1 d2 hd2)
      | inr hc1 =>
        have lo1 : (37 * 1 + 5) * (N0 + 1) < (37 * 2) * B := lb_from 2 1 37 5 X1 B (N0 + 1) hX1 (Euc67.lin_lb 163 3 37 5 X1 (N0 + 1) hc1 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
        exact (contra (37 * 1 + 5) (37 * 2) 2 1 (N0 + 1) B lo1 ub0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
    | inr hle1 =>
      obtain ⟨Y1, hY1⟩ := EisEuclid.le_dest _ _ hle1
      have hv1 : Int.natAbs (Int.ofNat (1 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y1 := Euc67.absw d2 hd2 _ Y1 (Or.inr (by rw [hr2]; exact wneg (1 + 1) 1 Y1 B N0 d2 hY1))
      cases Nat.lt_or_ge (163 * (Y1 * Y1)) (3 * ((N0 + 1) * (N0 + 1))) with
      | inl hf1 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 1 Y1 hv1 hf1 (rs2_1 d2 hd2)
      | inr he1 =>
        have up1 : (37 * 2) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 2 1 37 5 Y1 B (N0 + 1) 32 hY1 (Euc67.lin_lb 163 3 37 5 Y1 (N0 + 1) he1 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
        cases Nat.le_total (1 * (N0 + 1)) (3 * B) with
        | inl hge2 =>
          obtain ⟨X2, hX2⟩ := EisEuclid.le_dest _ _ hge2
          have hw2 : Int.natAbs (Int.ofNat (2 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X2 := Euc67.absw d2 hd2 _ X2 (Or.inl (by rw [hr2]; exact wpos (2 + 1) 1 X2 B N0 d2 hX2))
          cases Nat.lt_or_ge (163 * (X2 * X2)) (3 * ((N0 + 1) * (N0 + 1))) with
          | inl hb2 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 2 X2 hw2 hb2 (rs3_1 d2 hd2)
          | inr hc2 =>
            have lo2 : (37 * 1 + 5) * (N0 + 1) < (37 * 3) * B := lb_from 3 1 37 5 X2 B (N0 + 1) hX2 (Euc67.lin_lb 163 3 37 5 X2 (N0 + 1) hc2 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
            cases Nat.le_total (2 * (N0 + 1)) (5 * B) with
            | inl hge3 =>
              obtain ⟨X3, hX3⟩ := EisEuclid.le_dest _ _ hge3
              have hw3 : Int.natAbs (Int.ofNat (4 + 1) * r2 + -(d2 * Int.ofNat 2 * Int.ofNat (N0 + 1))) = X3 := Euc67.absw d2 hd2 _ X3 (Or.inl (by rw [hr2]; exact wpos (4 + 1) 2 X3 B N0 d2 hX3))
              cases Nat.lt_or_ge (163 * (X3 * X3)) (3 * ((N0 + 1) * (N0 + 1))) with
              | inl hb3 => exact branchG N0 r1 r2 (d2 * Int.ofNat 2) 4 X3 hw3 hb3 (rs5_2 d2 hd2)
              | inr hc3 =>
                have lo3 : (37 * 2 + 5) * (N0 + 1) < (37 * 5) * B := lb_from 5 2 37 5 X3 B (N0 + 1) hX3 (Euc67.lin_lb 163 3 37 5 X3 (N0 + 1) hc3 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                cases Nat.le_total (3 * (N0 + 1)) (7 * B) with
                | inl hge4 =>
                  obtain ⟨X4, hX4⟩ := EisEuclid.le_dest _ _ hge4
                  have hw4 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 3 * Int.ofNat (N0 + 1))) = X4 := Euc67.absw d2 hd2 _ X4 (Or.inl (by rw [hr2]; exact wpos (6 + 1) 3 X4 B N0 d2 hX4))
                  cases Nat.lt_or_ge (163 * (X4 * X4)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hb4 => exact branchG N0 r1 r2 (d2 * Int.ofNat 3) 6 X4 hw4 hb4 (rs7_3 d2 hd2)
                  | inr hc4 =>
                    have lo4 : (37 * 3 + 5) * (N0 + 1) < (37 * 7) * B := lb_from 7 3 37 5 X4 B (N0 + 1) hX4 (Euc67.lin_lb 163 3 37 5 X4 (N0 + 1) hc4 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                    exact (contra (37 * 3 + 5) (37 * 7) (37 * 2) 32 (N0 + 1) B lo4 up1 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
                | inr hle4 =>
                  obtain ⟨Y4, hY4⟩ := EisEuclid.le_dest _ _ hle4
                  have hv4 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 3 * Int.ofNat (N0 + 1))) = Y4 := Euc67.absw d2 hd2 _ Y4 (Or.inr (by rw [hr2]; exact wneg (6 + 1) 3 Y4 B N0 d2 hY4))
                  cases Nat.lt_or_ge (163 * (Y4 * Y4)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hf4 => exact branchG N0 r1 r2 (d2 * Int.ofNat 3) 6 Y4 hv4 hf4 (rs7_3 d2 hd2)
                  | inr he4 =>
                    have up4 : (37 * 7) * B ≤ 106 * (N0 + 1) := Nat.le_of_lt (ub_from 7 3 37 5 Y4 B (N0 + 1) 106 hY4 (Euc67.lin_lb 163 3 37 5 Y4 (N0 + 1) he4 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                    exact (contra (37 * 2 + 5) (37 * 5) (37 * 7) 106 (N0 + 1) B lo3 up4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
            | inr hle3 =>
              obtain ⟨Y3, hY3⟩ := EisEuclid.le_dest _ _ hle3
              have hv3 : Int.natAbs (Int.ofNat (4 + 1) * r2 + -(d2 * Int.ofNat 2 * Int.ofNat (N0 + 1))) = Y3 := Euc67.absw d2 hd2 _ Y3 (Or.inr (by rw [hr2]; exact wneg (4 + 1) 2 Y3 B N0 d2 hY3))
              cases Nat.lt_or_ge (163 * (Y3 * Y3)) (3 * ((N0 + 1) * (N0 + 1))) with
              | inl hf3 => exact branchG N0 r1 r2 (d2 * Int.ofNat 2) 4 Y3 hv3 hf3 (rs5_2 d2 hd2)
              | inr he3 =>
                have up3 : (37 * 5) * B ≤ 69 * (N0 + 1) := Nat.le_of_lt (ub_from 5 2 37 5 Y3 B (N0 + 1) 69 hY3 (Euc67.lin_lb 163 3 37 5 Y3 (N0 + 1) he3 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                exact (contra (37 * 1 + 5) (37 * 3) (37 * 5) 69 (N0 + 1) B lo2 up3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
        | inr hle2 =>
          obtain ⟨Y2, hY2⟩ := EisEuclid.le_dest _ _ hle2
          have hv2 : Int.natAbs (Int.ofNat (2 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y2 := Euc67.absw d2 hd2 _ Y2 (Or.inr (by rw [hr2]; exact wneg (2 + 1) 1 Y2 B N0 d2 hY2))
          cases Nat.lt_or_ge (163 * (Y2 * Y2)) (3 * ((N0 + 1) * (N0 + 1))) with
          | inl hf2 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 2 Y2 hv2 hf2 (rs3_1 d2 hd2)
          | inr he2 =>
            have up2 : (37 * 3) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 3 1 37 5 Y2 B (N0 + 1) 32 hY2 (Euc67.lin_lb 163 3 37 5 Y2 (N0 + 1) he2 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
            cases Nat.le_total (1 * (N0 + 1)) (4 * B) with
            | inl hge5 =>
              obtain ⟨X5, hX5⟩ := EisEuclid.le_dest _ _ hge5
              have hw5 : Int.natAbs (Int.ofNat (3 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X5 := Euc67.absw d2 hd2 _ X5 (Or.inl (by rw [hr2]; exact wpos (3 + 1) 1 X5 B N0 d2 hX5))
              cases Nat.lt_or_ge (163 * (X5 * X5)) (3 * ((N0 + 1) * (N0 + 1))) with
              | inl hb5 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 3 X5 hw5 hb5 (rs4_1 d2 hd2)
              | inr hc5 =>
                have lo5 : (37 * 1 + 5) * (N0 + 1) < (37 * 4) * B := lb_from 4 1 37 5 X5 B (N0 + 1) hX5 (Euc67.lin_lb 163 3 37 5 X5 (N0 + 1) hc5 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                cases Nat.le_total (2 * (N0 + 1)) (7 * B) with
                | inl hge6 =>
                  obtain ⟨X6, hX6⟩ := EisEuclid.le_dest _ _ hge6
                  have hw6 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 2 * Int.ofNat (N0 + 1))) = X6 := Euc67.absw d2 hd2 _ X6 (Or.inl (by rw [hr2]; exact wpos (6 + 1) 2 X6 B N0 d2 hX6))
                  cases Nat.lt_or_ge (163 * (X6 * X6)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hb6 => exact branchG N0 r1 r2 (d2 * Int.ofNat 2) 6 X6 hw6 hb6 (rs7_2 d2 hd2)
                  | inr hc6 =>
                    have lo6 : (37 * 2 + 5) * (N0 + 1) < (37 * 7) * B := lb_from 7 2 37 5 X6 B (N0 + 1) hX6 (Euc67.lin_lb 163 3 37 5 X6 (N0 + 1) hc6 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                    exact (contra (37 * 2 + 5) (37 * 7) (37 * 3) 32 (N0 + 1) B lo6 up2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
                | inr hle6 =>
                  obtain ⟨Y6, hY6⟩ := EisEuclid.le_dest _ _ hle6
                  have hv6 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 2 * Int.ofNat (N0 + 1))) = Y6 := Euc67.absw d2 hd2 _ Y6 (Or.inr (by rw [hr2]; exact wneg (6 + 1) 2 Y6 B N0 d2 hY6))
                  cases Nat.lt_or_ge (163 * (Y6 * Y6)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hf6 => exact branchG N0 r1 r2 (d2 * Int.ofNat 2) 6 Y6 hv6 hf6 (rs7_2 d2 hd2)
                  | inr he6 =>
                    have up6 : (37 * 7) * B ≤ 69 * (N0 + 1) := Nat.le_of_lt (ub_from 7 2 37 5 Y6 B (N0 + 1) 69 hY6 (Euc67.lin_lb 163 3 37 5 Y6 (N0 + 1) he6 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                    exact (contra (37 * 1 + 5) (37 * 4) (37 * 7) 69 (N0 + 1) B lo5 up6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
            | inr hle5 =>
              obtain ⟨Y5, hY5⟩ := EisEuclid.le_dest _ _ hle5
              have hv5 : Int.natAbs (Int.ofNat (3 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y5 := Euc67.absw d2 hd2 _ Y5 (Or.inr (by rw [hr2]; exact wneg (3 + 1) 1 Y5 B N0 d2 hY5))
              cases Nat.lt_or_ge (163 * (Y5 * Y5)) (3 * ((N0 + 1) * (N0 + 1))) with
              | inl hf5 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 3 Y5 hv5 hf5 (rs4_1 d2 hd2)
              | inr he5 =>
                have up5 : (37 * 4) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 4 1 37 5 Y5 B (N0 + 1) 32 hY5 (Euc67.lin_lb 163 3 37 5 Y5 (N0 + 1) he5 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                cases Nat.le_total (1 * (N0 + 1)) (5 * B) with
                | inl hge7 =>
                  obtain ⟨X7, hX7⟩ := EisEuclid.le_dest _ _ hge7
                  have hw7 : Int.natAbs (Int.ofNat (4 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X7 := Euc67.absw d2 hd2 _ X7 (Or.inl (by rw [hr2]; exact wpos (4 + 1) 1 X7 B N0 d2 hX7))
                  cases Nat.lt_or_ge (163 * (X7 * X7)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hb7 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 4 X7 hw7 hb7 (rs5_1 d2 hd2)
                  | inr hc7 =>
                    have lo7 : (37 * 1 + 5) * (N0 + 1) < (37 * 5) * B := lb_from 5 1 37 5 X7 B (N0 + 1) hX7 (Euc67.lin_lb 163 3 37 5 X7 (N0 + 1) hc7 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                    exact (contra (37 * 1 + 5) (37 * 5) (37 * 4) 32 (N0 + 1) B lo7 up5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
                | inr hle7 =>
                  obtain ⟨Y7, hY7⟩ := EisEuclid.le_dest _ _ hle7
                  have hv7 : Int.natAbs (Int.ofNat (4 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y7 := Euc67.absw d2 hd2 _ Y7 (Or.inr (by rw [hr2]; exact wneg (4 + 1) 1 Y7 B N0 d2 hY7))
                  cases Nat.lt_or_ge (163 * (Y7 * Y7)) (3 * ((N0 + 1) * (N0 + 1))) with
                  | inl hf7 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 4 Y7 hv7 hf7 (rs5_1 d2 hd2)
                  | inr he7 =>
                    have up7 : (37 * 5) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 5 1 37 5 Y7 B (N0 + 1) 32 hY7 (Euc67.lin_lb 163 3 37 5 Y7 (N0 + 1) he7 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                    cases Nat.le_total (1 * (N0 + 1)) (6 * B) with
                    | inl hge8 =>
                      obtain ⟨X8, hX8⟩ := EisEuclid.le_dest _ _ hge8
                      have hw8 : Int.natAbs (Int.ofNat (5 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X8 := Euc67.absw d2 hd2 _ X8 (Or.inl (by rw [hr2]; exact wpos (5 + 1) 1 X8 B N0 d2 hX8))
                      cases Nat.lt_or_ge (163 * (X8 * X8)) (3 * ((N0 + 1) * (N0 + 1))) with
                      | inl hb8 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 5 X8 hw8 hb8 (rs6_1 d2 hd2)
                      | inr hc8 =>
                        have lo8 : (37 * 1 + 5) * (N0 + 1) < (37 * 6) * B := lb_from 6 1 37 5 X8 B (N0 + 1) hX8 (Euc67.lin_lb 163 3 37 5 X8 (N0 + 1) hc8 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                        exact (contra (37 * 1 + 5) (37 * 6) (37 * 5) 32 (N0 + 1) B lo8 up7 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
                    | inr hle8 =>
                      obtain ⟨Y8, hY8⟩ := EisEuclid.le_dest _ _ hle8
                      have hv8 : Int.natAbs (Int.ofNat (5 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y8 := Euc67.absw d2 hd2 _ Y8 (Or.inr (by rw [hr2]; exact wneg (5 + 1) 1 Y8 B N0 d2 hY8))
                      cases Nat.lt_or_ge (163 * (Y8 * Y8)) (3 * ((N0 + 1) * (N0 + 1))) with
                      | inl hf8 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 5 Y8 hv8 hf8 (rs6_1 d2 hd2)
                      | inr he8 =>
                        have up8 : (37 * 6) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 6 1 37 5 Y8 B (N0 + 1) 32 hY8 (Euc67.lin_lb 163 3 37 5 Y8 (N0 + 1) he8 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                        cases Nat.le_total (1 * (N0 + 1)) (7 * B) with
                        | inl hge9 =>
                          obtain ⟨X9, hX9⟩ := EisEuclid.le_dest _ _ hge9
                          have hw9 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = X9 := Euc67.absw d2 hd2 _ X9 (Or.inl (by rw [hr2]; exact wpos (6 + 1) 1 X9 B N0 d2 hX9))
                          cases Nat.lt_or_ge (163 * (X9 * X9)) (3 * ((N0 + 1) * (N0 + 1))) with
                          | inl hb9 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 6 X9 hw9 hb9 (rs7_1 d2 hd2)
                          | inr hc9 =>
                            have lo9 : (37 * 1 + 5) * (N0 + 1) < (37 * 7) * B := lb_from 7 1 37 5 X9 B (N0 + 1) hX9 (Euc67.lin_lb 163 3 37 5 X9 (N0 + 1) hc9 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0))
                            exact (contra (37 * 1 + 5) (37 * 7) (37 * 6) 32 (N0 + 1) B lo9 up8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim
                        | inr hle9 =>
                          obtain ⟨Y9, hY9⟩ := EisEuclid.le_dest _ _ hle9
                          have hv9 : Int.natAbs (Int.ofNat (6 + 1) * r2 + -(d2 * Int.ofNat 1 * Int.ofNat (N0 + 1))) = Y9 := Euc67.absw d2 hd2 _ Y9 (Or.inr (by rw [hr2]; exact wneg (6 + 1) 1 Y9 B N0 d2 hY9))
                          cases Nat.lt_or_ge (163 * (Y9 * Y9)) (3 * ((N0 + 1) * (N0 + 1))) with
                          | inl hf9 => exact branchG N0 r1 r2 (d2 * Int.ofNat 1) 6 Y9 hv9 hf9 (rs7_1 d2 hd2)
                          | inr he9 =>
                            have up9 : (37 * 7) * B ≤ 32 * (N0 + 1) := Nat.le_of_lt (ub_from 7 1 37 5 Y9 B (N0 + 1) 32 hY9 (Euc67.lin_lb 163 3 37 5 Y9 (N0 + 1) he9 (Nat.le_of_ble_eq_true rfl) (Nat.zero_lt_succ N0)) rfl)
                            exact (contra 5 37 (37 * 7) 32 (N0 + 1) B lb0 up9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).elim

end Euc163

#print axioms Euc163.nrm_mulD
#print axioms Euc163.nrm_scal
#print axioms Euc163.natRes
#print axioms Euc163.resN
#print axioms Euc163.resc_gen
#print axioms Euc163.shift
#print axioms Euc163.branchG
#print axioms Euc163.lb_from
#print axioms Euc163.ub_from
#print axioms Euc163.contra
#print axioms Euc163.wpos
#print axioms Euc163.wneg
#print axioms Euc163.rs2_1
#print axioms Euc163.rs3_1
#print axioms Euc163.rs5_2
#print axioms Euc163.rs7_3
#print axioms Euc163.rs4_1
#print axioms Euc163.rs7_2
#print axioms Euc163.rs5_1
#print axioms Euc163.rs6_1
#print axioms Euc163.rs7_1
#print axioms Euc163.dh163_r
