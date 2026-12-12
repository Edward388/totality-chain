/-
  hodge/APPair1.lean — T41 cycle 269 (goal G8b): the hypothesis of APPair.ap_pair_bal for a = 1 holds for every q ≥ 3,
  so AP(m/4) + (m/2 + 4, m − 8) is a balanced character for every m = 4q ≥ 12, with no hypothesis.

  Lean 4 core plus hodge/APPair, hodge/GcdHand (GH, GF, gcd_go, div_mod, filter_all), lib/NatNorm.
    dvd_sub_form   d·a = r + d·k ⇒ d ∣ r
    dvd_mod        d ∣ n, d ∣ m, m > 0 ⇒ d ∣ n mod m
    dvd_gcd        d ∣ m, d ∣ n ⇒ d ∣ gcd m n        (fuel induction on core's gcd, as GcdHand.two_dvd_gcd)
    good_unit      gcd t 4q = 1, q ≥ 3 ⇒ t mod q ∉ {0, q/2}
    ap_pair_bal1   bal (4q) [1, 1+q, 1+2q, 1+3q, 2q+4, b]  for 8 + b = 4q, q ≥ 3
-/
import hodge.APPair

namespace APPair1
open ModHand HalfGeneral Indecomp GcdHand APPair

theorem dvd_sub_form (d r : Nat) : ∀ k a, d * a = r + d * k → ∃ c, r = d * c
  | 0, a, h => ⟨a, by rw [h]; rfl⟩
  | k + 1, a, h => by
    cases a with
    | zero =>
      have h' : 0 = (r + d * k) + d := by rw [← ((show (r) + (d)*((k)+1) = (r) + (d)*(k) + (d) from NatNorm.sound [r, d, k] (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.lit 1)))) (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 1)) rfl))]; exact h
      cases d with
      | zero => exact ⟨0, by rw [((show (r) + 0*(k) + 0 = (r) from NatNorm.sound [r, k] (.add (.add (.var 0) (.mul (.lit 0) (.var 1))) (.lit 0)) (.var 0) rfl))] at h'; rw [← h']⟩
      | succ d' => exact Nat.noConfusion h'
    | succ a' =>
      have h' : d * a' + d = (r + d * k) + d := by
        rw [← ((show (r) + (d)*((k)+1) = (r) + (d)*(k) + (d) from NatNorm.sound [r, d, k] (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.lit 1)))) (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 1)) rfl)), ← h]; exact ((show (d)*(a') + (d) = (d)*((a') + 1) from NatNorm.sound [d, a'] (.add (.mul (.var 0) (.var 1)) (.var 0)) (.mul (.var 0) (.add (.var 1) (.lit 1))) rfl))
      exact dvd_sub_form d r k a' (add_right_cancel' _ _ _ h')

theorem dvd_mod (d n m : Nat) (hm : 0 < m) (hn : ∃ a, n = d * a) (hmd : ∃ b, m = d * b) : ∃ c, n % m = d * c := by
  have ⟨k, hk⟩ := decomp n m hm
  have ⟨a, ha⟩ := hn
  have ⟨b, hb⟩ := hmd
  apply dvd_sub_form d (n % m) (b * k) a
  rw [← ha]
  calc n = n % m + m * k := hk
    _ = n % m + d * (b * k) := by rw [hb, ((show (d)*(b)*(k) = (d)*((b)*(k)) from NatNorm.sound [d, b, k] (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl))]

theorem dvd_go (d : Nat) : ∀ (f : Nat) (x : (_ : Nat) ×' Nat) (hf : GH x < f),
    (∃ a, x.1 = d * a) → (∃ b, x.2 = d * b) → ∃ c, WellFounded.Nat.fix.go GH GF f x hf = d * c
  | 0, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, ⟨m, n⟩, hf, hm, hn => by
    show ∃ c, (if h : m = 0 then n else WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _) = d * c
    by_cases h0 : m = 0
    · rw [dite_eq_left h0]; exact hn
    · rw [dite_eq_right h0]
      exact dvd_go d f ⟨n % m, m⟩ _ (dvd_mod d n m (Nat.pos_of_ne_zero h0) hn hm) hm

theorem dvd_gcd (d m n : Nat) (hm : ∃ a, m = d * a) (hn : ∃ b, n = d * b) : ∃ c, Nat.gcd m n = d * c := by
  rw [gcd_go]; exact dvd_go d _ ⟨m, n⟩ _ hm hn

/-- 1 = d·c forces d = 1. -/
theorem one_eq_mul (d c : Nat) (h : 1 = d * c) (hd : 2 ≤ d) : False := by
  cases c with
  | zero => exact Nat.noConfusion h
  | succ c' =>
    have e : d * (c' + 1) = d + d * c' := ((show (d)*((c')+1) = (d) + (d)*(c') from NatNorm.sound [d, c'] (.mul (.var 0) (.add (.var 1) (.lit 1))) (.add (.var 0) (.mul (.var 0) (.var 1))) rfl))
    rw [e] at h
    have : 2 ≤ 1 := Nat.le_trans hd (h ▸ Nat.le_add_right d (d * c'))
    exact absurd this (Nat.not_succ_le_self 1)

/-- **For a unit t of 4q (q ≥ 3), t mod q is neither 0 nor q/2.** -/
theorem good_unit (q t : Nat) (hq : 3 ≤ q) (hg : Nat.gcd t (4 * q) = 1) : good q 1 t = true := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hq
  have ⟨N, hN⟩ := decomp t q hq0
  have ht1 : t * 1 = t := Nat.mul_one t
  show (!(Nat.beq ((t * 1) % q) 0) && !(Nat.beq ((t * 1) % q + (t * 1) % q) q)) = true
  rw [ht1]
  cases g1 : Nat.beq (t % q) 0 with
  | true =>
    have e := Nat.eq_of_beq_eq_true g1
    rw [e, Nat.zero_add] at hN
    have ⟨c, hc⟩ := dvd_gcd q t (4 * q) ⟨N, hN⟩ ⟨4, Nat.mul_comm 4 q⟩
    rw [hg] at hc
    exact absurd (one_eq_mul q c hc (Nat.le_trans (Nat.le_succ 2) hq)) id
  | false =>
    cases g2 : Nat.beq (t % q + t % q) q with
    | false => rfl
    | true =>
      have e := Nat.eq_of_beq_eq_true g2
      -- ρ = t mod q divides t = ρ(1 + 2N) and 4q = ρ·8
      have ht : t = t % q * (1 + 2 * N) := by
        rw [((show (t % q)*(1 + 2*(N)) = (t % q) + ((t % q) + (t % q))*(N) from NatNorm.sound [t % q, N] (.mul (.var 0) (.add (.lit 1) (.mul (.lit 2) (.var 1)))) (.add (.var 0) (.mul (.add (.var 0) (.var 0)) (.var 1))) rfl)), e]; exact hN
      have h4 : 4 * q = t % q * 8 := by
        calc 4 * q = 4 * (t % q + t % q) := by rw [e]
          _ = t % q * 8 := ((show 4*((t % q) + (t % q)) = (t % q)*8 from NatNorm.sound [t % q] (.mul (.lit 4) (.add (.var 0) (.var 0))) (.mul (.var 0) (.lit 8)) rfl))
      have ⟨c, hc⟩ := dvd_gcd (t % q) t (4 * q) ⟨_, ht⟩ ⟨8, h4⟩
      rw [hg] at hc
      have h2 : 2 ≤ t % q := by
        cases Nat.lt_or_ge (t % q) 2 with
        | inr h => exact h
        | inl h =>
          have h1 : t % q ≤ 1 := Nat.le_of_lt_succ h
          have h' : t % q + t % q ≤ 1 + 1 :=
            Nat.le_trans (Nat.add_le_add_left h1 (t % q)) (Nat.add_le_add_right h1 1)
          rw [e] at h'
          exact absurd (Nat.le_trans hq h') (Nat.not_succ_le_self 2)
      exact absurd (one_eq_mul _ c hc h2) id

/-- **AP(m/4) + (m/2 + 4, m − 8) is balanced for every m = 4q ≥ 12.** -/
theorem ap_pair_bal1 (q b : Nat) (hq : 3 ≤ q) (hb : 8 + b = 4 * q) :
    bal (4 * q) [1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q + 4 * 1, b] = true :=
  ap_pair_bal q 1 b (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hq) hb
    (filter_all _ _ (fun t hg => good_unit q t hq (Nat.eq_of_beq_eq_true hg)) _)

end APPair1

#print axioms APPair1.dvd_sub_form
#print axioms APPair1.dvd_mod
#print axioms APPair1.dvd_go
#print axioms APPair1.dvd_gcd
#print axioms APPair1.one_eq_mul
#print axioms APPair1.good_unit
#print axioms APPair1.ap_pair_bal1
