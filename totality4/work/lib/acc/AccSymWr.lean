/-
  lib/acc/AccSymWr.lean — T46 shared library, P vs NP cell 5' (round 293, W37: BBR comparison). Avoids W44 (works with
  zero sets only) and W39 (no averaging). Abstract false-zero lemma for weak representations of MOD_q by two periodic
  components: if component 1 has zero set Z1 periodic with period P1, component 2 has Z2 periodic with period P2,
  gcd(q, P2) = 1 and q does not divide P1, and "Z1 s ∧ Z2 s ⇔ q | s" for all s ≤ N, then N < P1 or N < q·P2
  (false_zero; witness s = P1, using an inverse of q modulo P2 from LibCRT.inv_mod). Both orientations give
  period_lin: N < q·P1 or N < q·P2 — a symmetric MOD_6 polynomial weakly representing MOD_q (mod-2 part of period
  2^a, mod-3 part of period 3^b by Lucas, AccChPer) needs max(2^a, 3^b) > N/q: linear, unlike the O(√N) of OR
  (Barrington–Beigel–Rudich 1994, Thm 2.1, original read).
    md_self, cong_inv, false_zero, lt_mul, period_lin
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRT

namespace LibAccSymWr
open LibMod

theorem md_self {P : Nat} (hP : 0 < P) : md P P = 0 :=
  md_zero_of_dvd hP ⟨1, (Nat.mul_one P).symm⟩

theorem cong_inv {P q u : Nat} (hP : 0 < P) (hu : md P (q * u) = md P 1) (x : Nat) :
    md P (q * md P (u * x)) = md P x := by
  rw [md_mul_r hP q (u * x)]
  have e : q * (u * x) = (q * u) * x := by lib_nat
  rw [e, ← md_mul_l hP (q * u) x, hu, md_mul_l hP 1 x, Nat.one_mul]

/-- **False zero at s = P1.** -/
theorem false_zero (Z1 Z2 : Nat → Prop) (P1 P2 q N : Nat) (hP1 : 0 < P1) (hP2 : 0 < P2) (hq0 : 0 < q)
    (a1 : ∀ s, Z1 (md P1 s) → Z1 s) (a2 : ∀ s, Z2 (md P2 s) → Z2 s) (b2 : ∀ s, Z2 s → Z2 (md P2 s))
    (hz : ∀ s, s ≤ N → md q s = 0 → Z1 s ∧ Z2 s) (hn : ∀ s, s ≤ N → Z1 s → Z2 s → md q s = 0)
    (hc : ∀ d, d ∣ q → d ∣ P2 → d = 1) (hq : md q P1 ≠ 0) : N < P1 ∨ N < q * P2 :=
  match Nat.lt_or_ge N P1 with
  | .inl h => .inl h
  | .inr h1 => match Nat.lt_or_ge N (q * P2) with
    | .inl h => .inr h
    | .inr h2 => by
      obtain ⟨u, hu⟩ := LibCRT.inv_mod hP2 hc
      have hj : md P2 (u * P1) < P2 := md_lt hP2 _
      have hle : q * md P2 (u * P1) ≤ N :=
        Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_of_lt hj)) h2
      have z2 : Z2 (q * md P2 (u * P1)) := (hz _ hle (md_zero_of_dvd hq0 ⟨_, rfl⟩)).2
      have z2' := b2 _ z2
      rw [cong_inv hP2 hu P1] at z2'
      have z1 : Z1 0 := (hz 0 (Nat.zero_le N) (md_zero_of_dvd hq0 ⟨0, rfl⟩)).1
      have z1' : Z1 (md P1 P1) := (md_self hP1).symm ▸ z1
      exact absurd (hn P1 h1 (a1 P1 z1') (a2 P1 z2')) hq

theorem lt_mul {N P q : Nat} (hq0 : 0 < q) (h : N < P) : N < q * P :=
  Nat.lt_of_lt_of_le h (match q, hq0 with
    | k + 1, _ => by
      show P ≤ (k + 1) * P
      have e : (k + 1) * P = P + k * P := by lib_nat
      rw [e]; exact Nat.le_add_right P (k * P))

/-- **Both orientations: one period exceeds N/q.** -/
theorem period_lin (Z1 Z2 : Nat → Prop) (P1 P2 q N : Nat) (hP1 : 0 < P1) (hP2 : 0 < P2) (hq0 : 0 < q)
    (a1 : ∀ s, Z1 (md P1 s) → Z1 s)
    (a2 : ∀ s, Z2 (md P2 s) → Z2 s) (b2 : ∀ s, Z2 s → Z2 (md P2 s))
    (hz : ∀ s, s ≤ N → md q s = 0 → Z1 s ∧ Z2 s) (hn : ∀ s, s ≤ N → Z1 s → Z2 s → md q s = 0)
    (hc2 : ∀ d, d ∣ q → d ∣ P2 → d = 1) (hq1 : md q P1 ≠ 0) : N < q * P1 ∨ N < q * P2 :=
  match false_zero Z1 Z2 P1 P2 q N hP1 hP2 hq0 a1 a2 b2 hz hn hc2 hq1 with
  | .inl h => .inl (lt_mul hq0 h)
  | .inr h => .inr h

end LibAccSymWr

#print axioms LibAccSymWr.md_self
#print axioms LibAccSymWr.cong_inv
#print axioms LibAccSymWr.false_zero
#print axioms LibAccSymWr.lt_mul
#print axioms LibAccSymWr.period_lin
