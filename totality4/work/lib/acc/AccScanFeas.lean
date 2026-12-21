/-
  lib/acc/AccScanFeas.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: non-vacuity of the parameter
  hypotheses of scan_wit_ampK. With m = 0 (field prime k 0 + 1 = 3, prime1_k0), for every output length M and
  witness length n there are t, kk, t2, μ, e, d satisfying k 0 + 1 ≤ 2^(t+1), M ≤ 3^kk, t2 + 1 = 3·2^t,
  μ + e = (t2 + 1) + t2, 2·n·(2^μ·2^μ) ≤ 2^(t2+1), 2^q·2^M·2^e ≤ d and the success condition
  2·(M·d) < 2^(2q)·2^M of the scan, q = 3·2^(t+1) (scan_feasible; μ = M, t = M + n + 1).
    no_two, no_big, prime1_k0, lt_pow, le_pow3, scan_feasible
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLBitHall

namespace LibAccScanFeas
open LibEulerCrit LibZp LibAccTailParam LibAccAmpGFP3 LibAccLChkPoly

theorem no_two : ∀ c : Nat, 3 = 2 * c → False
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | c + 2, h => by
    have e : 2 * (c + 2) = 2 * c + 4 := by lib_nat
    have h4 : 4 ≤ 2 * (c + 2) := by rw [e]; exact Nat.le_add_left 4 _
    rw [← h] at h4
    exact absurd h4 (by decide)

theorem no_big (d : Nat) : ∀ c : Nat, 3 = (d + 4) * c → False
  | 0, h => absurd h (by show ¬ 3 = (d + 4) * 0; rw [Nat.mul_zero]; decide)
  | c + 1, h => by
    have e : (d + 4) * (c + 1) = ((d + 4) * c + d) + 4 := by lib_nat
    have h4 : 4 ≤ (d + 4) * (c + 1) := by rw [e]; exact Nat.le_add_left 4 _
    rw [← h] at h4
    exact absurd h4 (by decide)

/-- **3 is prime** (the field Z/3 with m = 0). -/
theorem prime1_k0 : Prime1 (k 0) := fun d hd =>
  match hd with
  | ⟨c, hc⟩ =>
    match d, hc with
    | 0, hc => absurd hc (by show ¬ 3 = 0 * c; rw [Nat.zero_mul]; decide)
    | 1, _ => Or.inl rfl
    | 2, hc => absurd hc (no_two c)
    | 3, _ => Or.inr rfl
    | d + 4, hc => absurd hc (no_big d c)

theorem lt_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := lt_pow n
    show n + 1 < 2 ^ n * 2
    have e : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by generalize 2 ^ n = a; lib_nat
    rw [e]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_add_of_pos_right (pw_pos 2 (Nat.le_succ 1) n))

theorem le_pow3 : ∀ M : Nat, M ≤ 3 ^ M
  | 0 => Nat.zero_le 1
  | M + 1 => by
    have ih := le_pow3 M
    have h1 : 1 ≤ 3 ^ M := pw_pos 3 (by decide) M
    show M + 1 ≤ 3 ^ M * 3
    have e : 3 ^ M * 3 = 3 ^ M + (3 ^ M + 3 ^ M) := by generalize 3 ^ M = a; lib_nat
    rw [e]
    exact Nat.add_le_add ih (Nat.le_trans h1 (Nat.le_add_right _ _))

/-- **All parameter hypotheses of the scan hold together.** -/
theorem scan_feasible (M n : Nat) :
    ∃ t kk t2 μ e d : Nat, k 0 + 1 ≤ 2 ^ (t + 1) ∧ M ≤ (k 0 + 1) ^ kk ∧ t2 + 1 = (k 0 + 1) * 2 ^ t ∧
      μ + e = (t2 + 1) + t2 ∧ 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1) ∧
      2 ^ ((k 0 + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d ∧
      2 * (M * d) < 2 ^ (2 * ((k 0 + 1) * 2 ^ (t + 1))) * 2 ^ M := by
  have hP : 1 ≤ (k 0 + 1) * 2 ^ (M + n + 1) :=
    Nat.mul_le_mul (show 1 ≤ k 0 + 1 by decide) (pw_pos 2 (Nat.le_succ 1) (M + n + 1))
  match Nat.le.dest hP with
  | ⟨t2, ht2'⟩ =>
    have ht2 : t2 + 1 = (k 0 + 1) * 2 ^ (M + n + 1) := by rw [← ht2']; exact Nat.add_comm t2 1
    -- t2 + 1 is at least 2M + n + 1
    have hbig : 2 * M + n + 1 ≤ t2 + 1 := by
      rw [ht2]
      have hs := succ_le_pow (M + n)
      show 2 * M + n + 1 ≤ 3 * 2 ^ (M + n + 1)
      have e : 3 * 2 ^ (M + n + 1) = 2 ^ (M + n + 1) + (2 ^ (M + n + 1) + 2 ^ (M + n + 1)) := by
        generalize 2 ^ (M + n + 1) = a; lib_nat
      rw [e]
      have e2 : 2 * M + n + 1 = (M + n + 1) + M := by lib_nat
      rw [e2]
      exact Nat.add_le_add hs (Nat.le_trans (Nat.le_trans (Nat.le_add_right M (n + 1)) hs) (Nat.le_add_right _ _))
    have hMt : M ≤ (t2 + 1) + t2 := by
      have h1 : M ≤ 2 * M + n := by
        have e : 2 * M + n = M + (M + n) := by lib_nat
        rw [e]; exact Nat.le_add_right M _
      exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_succ_le_succ hbig) (Nat.le_add_left t2 (t2 + 1)))
    match Nat.le.dest hMt with
    | ⟨e, he⟩ =>
      have hq : (k 0 + 1) * 2 ^ (M + n + 1 + 1) = M + e + 1 := by
        rw [q_split (k 0 + 1) (M + n + 1) t2 ht2, ← he]
      refine ⟨M + n + 1, M, t2, M, e, 2 ^ ((k 0 + 1) * 2 ^ (M + n + 1 + 1)) * 2 ^ M * 2 ^ e, ?_, le_pow3 M, ht2, he, ?_,
        Nat.le_refl _, ?_⟩
      · -- 3 ≤ 2^(t+1)
        have h4 : 2 ^ 2 ≤ 2 ^ (M + n + 1 + 1) :=
          LibAccNWDnf.pw_mono 2 _ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
        exact Nat.le_trans (by decide) h4
      · -- 2 n 4^M ≤ 2^(t2+1)
        have hn := Nat.le_of_lt (lt_pow n)
        have h1 : 2 * n * (2 ^ M * 2 ^ M) ≤ 2 * 2 ^ n * (2 ^ M * 2 ^ M) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 2) hn) (Nat.le_refl _)
        have h2 : 2 * 2 ^ n * (2 ^ M * 2 ^ M) = 2 ^ (2 * M + n + 1) := by
          have e : 2 * M + n + 1 = ((n + 1) + M) + M := by lib_nat
          rw [e, pw_add, pw_add, pw_add]
          show 2 * 2 ^ n * (2 ^ M * 2 ^ M) = 2 ^ n * (1 * 2) * 2 ^ M * 2 ^ M
          generalize 2 ^ n = a; generalize 2 ^ M = b; lib_nat
        exact Nat.le_trans h1 (h2 ▸ LibAccNWDnf.pw_mono _ _ hbig)
      · -- the success condition of the scan
        rw [hq]
        have hQ : 2 ^ (2 * (M + e + 1)) = 2 ^ M * 2 ^ e * 2 * 2 ^ (M + e + 1) := by
          have e1 : 2 * (M + e + 1) = M + e + 1 + (M + e + 1) := by lib_nat
          rw [e1, pw_add (2) (M + e + 1) (M + e + 1), pw_add 2 (M + e) 1, pw_add 2 M e]
        rw [hQ]
        have hpos : 0 < 2 * 2 ^ e * 2 ^ (M + e + 1) * 2 ^ M :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ 1) (pw_pos 2 (Nat.le_succ 1) e))
            (pw_pos 2 (Nat.le_succ 1) _)) (pw_pos 2 (Nat.le_succ 1) M)
        have e1 : 2 * (M * (2 ^ (M + e + 1) * 2 ^ M * 2 ^ e)) = M * (2 * 2 ^ e * 2 ^ (M + e + 1) * 2 ^ M) := by
          generalize 2 ^ (M + e + 1) = a; generalize 2 ^ M = b; generalize 2 ^ e = c; lib_nat
        have e2 : 2 ^ M * 2 ^ e * 2 * 2 ^ (M + e + 1) * 2 ^ M = 2 ^ M * (2 * 2 ^ e * 2 ^ (M + e + 1) * 2 ^ M) := by
          generalize 2 ^ (M + e + 1) = a; generalize 2 ^ M = b; generalize 2 ^ e = c; lib_nat
        rw [e1, e2]
        exact Nat.mul_lt_mul_of_lt_of_le (lt_pow M) (Nat.le_refl _) hpos

end LibAccScanFeas

#print axioms LibAccScanFeas.no_two
#print axioms LibAccScanFeas.no_big
#print axioms LibAccScanFeas.prime1_k0
#print axioms LibAccScanFeas.lt_pow
#print axioms LibAccScanFeas.le_pow3
#print axioms LibAccScanFeas.scan_feasible
