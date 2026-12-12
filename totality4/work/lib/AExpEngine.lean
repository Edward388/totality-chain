/-
  lib/AExpEngine.lean — T46 shared library (one engine for exponential equations a^m = c · b^k + 1):
    exp_engine   M ∣ c · b^K, the order of a mod M is U + 1 (one table), a^(U+1) ≡ 1 (mod N),
                 b^(V+1) ≡ 1 (mod N) and c · b^r + 1 ≢ 1 (mod N) for r ≤ V (one table)
                 ⇒  a^m ≠ c · b^(k + K) + 1 for all k, m
    (the pattern of AExp311, AExp313, AExp115, AExp117, AExp73, AExp193; tests below re-derive three of them,
     and two new ones: 5^m = 4 · 3^(k+2) + 1 and 13^m = 12 · 7^(k+2) + 1 are impossible)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExp311

namespace LibAExpEngine
open LibMod LibAPowCycle LibAExp311

/-- **Exponential equation engine.** -/
theorem exp_engine {a b c K M N U V W : Nat} (hM : 1 < M) (hN : 1 < N) (hW : c * b ^ K = M * W)
    (h1 : a ^ (U + 1) % M = 1) (t1 : allBelow (fun r => Nat.beq r 0 || !(Nat.beq (a ^ r % M) 1)) U = true)
    (h2 : a ^ (U + 1) % N = 1) (h3 : b ^ (V + 1) % N = 1)
    (t2 : allBelow (fun r => !(Nat.beq ((c * (b ^ r % N) + 1) % N) 1)) V = true) (k m : Nat)
    (h : a ^ m = c * b ^ (k + K) + 1) : False := by
  have hN0 : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  have eM : c * b ^ (k + K) + 1 = M * (W * b ^ k) + 1 := by
    rw [Nat.add_comm k K, pow_add_n, show c * (b ^ K * b ^ k) = c * b ^ K * b ^ k by
      generalize b ^ K = X; generalize b ^ k = Y; lib_nat, hW]
    generalize b ^ k = Y; lib_nat
  have hm1 : md M (a ^ m) = 1 := (md_unique hM (h.trans eM)).1
  obtain ⟨q, hq⟩ := order_of_table hM h1 t1 m hm1
  have hmd : md (U + 1) m = 0 := md_zero_of_dvd (Nat.succ_pos U) ⟨q, hq⟩
  have p2 : md N (a ^ (U + 1)) = 1 := (md_eq_mod hN0 _).trans h2
  have hN1 : md N (a ^ m) = 1 := by
    rw [pow_period hN p2 m, hmd]; exact md_one hN
  have p3 : md N (b ^ (V + 1)) = 1 := (md_eq_mod hN0 _).trans h3
  rw [h, md_affine hN0, pow_period hN p3 (k + K), md_eq_mod hN0, md_eq_mod hN0] at hN1
  have hr := allBelow_spec _ V t2 (md (V + 1) (k + K)) (Nat.le_of_lt_succ (md_lt (Nat.succ_pos V) (k + K)))
  change (!(Nat.beq ((c * (b ^ (md (V + 1) (k + K)) % N) + 1) % N) 1)) = true at hr
  rw [hN1] at hr
  exact Bool.noConfusion hr

/-- Test: 3^m = 2 · 11^(k+3) + 1 is impossible (AExp311.no_s_ge3). -/
theorem test311 (k m : Nat) (h : 3 ^ m = 2 * 11 ^ (k + 3) + 1) : False :=
  exp_engine (M := 1331) (N := 23) (U := 54) (V := 21) (W := 2) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) k m h

/-- Test: 11^m = 10 · 7^(k+1) + 1 is impossible (AExp117). -/
theorem test117 (k m : Nat) (h : 11 ^ m = 10 * 7 ^ (k + 1) + 1) : False :=
  exp_engine (M := 7) (N := 19) (U := 2) (V := 2) (W := 10) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) k m h

/-- Test: 7^m = 6 · 3^(k+1) + 1 is impossible (AExp73). -/
theorem test73 (k m : Nat) (h : 7 ^ m = 6 * 3 ^ (k + 1) + 1) : False :=
  exp_engine (M := 9) (N := 19) (U := 2) (V := 17) (W := 2) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) k m h

/-- New: 5^m = 4 · 3^(k+2) + 1 is impossible (mod 9: order 6; mod 7: 5^6 ≡ 1, table over 3 mod 7). -/
theorem exp53 (k m : Nat) (h : 5 ^ m = 4 * 3 ^ (k + 2) + 1) : False :=
  exp_engine (M := 9) (N := 7) (U := 5) (V := 5) (W := 4) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) k m h

/-- New: 13^m = 12 · 7^(k+2) + 1 is impossible (mod 49: order 14; mod 29: 13^14 ≡ 1, table over 7 mod 29). -/
theorem exp137 (k m : Nat) (h : 13 ^ m = 12 * 7 ^ (k + 2) + 1) : False :=
  exp_engine (M := 49) (N := 29) (U := 13) (V := 6) (W := 12) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) k m h

end LibAExpEngine

#print axioms LibAExpEngine.exp_engine
#print axioms LibAExpEngine.test311
#print axioms LibAExpEngine.test117
#print axioms LibAExpEngine.test73
#print axioms LibAExpEngine.exp53
#print axioms LibAExpEngine.exp137
