/-
  hodge/APPairGen.lean — T41 cycle 277 (goal G20): Euclid's lemma by hand through core gcd, and the first pair family
  for every start a: AP(a) + (m/2 + 4a, m − 8a) is balanced in m = 4q whenever 0 < a and 2a < q.

  Lean 4 core plus hodge/APPair1 (dvd_sub_form, dvd_gcd), hodge/APPair (ap_pair_bal, good), hodge/GcdHand, lib/NatNorm.
    euclid_go     d ∣ x₁a, d ∣ x₂a ⇒ d ∣ (go x)·a            (fuel recursion of core gcd)
    euclid        gcd t n = 1, d ∣ ta, d ∣ na ⇒ d ∣ a
    not_dvd_small 0 < y < q ⇒ ¬ q ∣ y
    good_gen      gcd t 4q = 1, 0 < a, 2a < q ⇒ good q a t
    ap_pair_bal_gen   bal (4q) [a, a+q, a+2q, a+3q, 2q+4a, b]  for 8a + b = 4q, 0 < a, 2a < q
-/
import hodge.APPair1

namespace APPairGen
open ModHand HalfGeneral Indecomp GcdHand APPair APPair1

theorem euclid_go (d a : Nat) : ∀ (f : Nat) (x : (_ : Nat) ×' Nat) (hf : GH x < f),
    (∃ i, x.1 * a = d * i) → (∃ j, x.2 * a = d * j) → ∃ k, WellFounded.Nat.fix.go GH GF f x hf * a = d * k
  | 0, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, ⟨m, n⟩, hf, hm, hn => by
    show ∃ k, (if h : m = 0 then n else WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _) * a = d * k
    by_cases h0 : m = 0
    · rw [dite_eq_left h0]; exact hn
    · rw [dite_eq_right h0]
      apply euclid_go d a f ⟨n % m, m⟩ _ _ hm
      -- n a = (n % m) a + (m a) k
      have ⟨k, hk⟩ := decomp n m (Nat.pos_of_ne_zero h0)
      have ⟨i, hi⟩ := hm
      have ⟨j, hj⟩ := hn
      apply dvd_sub_form d ((n % m) * a) (i * k) j
      rw [← hj]
      show n * a = n % m * a + d * (i * k)
      calc n * a = (n % m + m * k) * a := by rw [← hk]
        _ = n % m * a + (m * a) * k := ((show ((n % m) + (m)*(k))*(a) = (n % m)*(a) + ((m)*(a))*(k) from NatNorm.sound [n % m, m, k, a] (.mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (.add (.mul (.var 0) (.var 3)) (.mul (.mul (.var 1) (.var 3)) (.var 2))) rfl))
        _ = n % m * a + d * (i * k) := by rw [hi, ((show (d)*(i)*(k) = (d)*((i)*(k)) from NatNorm.sound [d, i, k] (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.mul (.var 1) (.var 2))) rfl))]

theorem euclid (t n d a : Nat) (hg : Nat.gcd t n = 1) (h1 : ∃ i, t * a = d * i) (h2 : ∃ j, n * a = d * j) :
    ∃ k, a = d * k := by
  have := euclid_go d a _ ⟨t, n⟩ (eager_gt t) h1 h2
  rw [← gcd_go, hg, Nat.one_mul] at this
  exact this

theorem not_dvd_small (q y k : Nat) (h0 : 0 < y) (hq : y < q) (h : y = q * k) : False := by
  cases k with
  | zero => rw [h, Nat.mul_zero] at h0; exact Nat.lt_irrefl 0 h0
  | succ k =>
    have : q ≤ y := by rw [h, ((show (q)*((k)+1) = (q) + (q)*(k) from NatNorm.sound [q, k] (.mul (.var 0) (.add (.var 1) (.lit 1))) (.add (.var 0) (.mul (.var 0) (.var 1))) rfl))]; exact Nat.le_add_right q _
    exact Nat.lt_irrefl y (Nat.lt_of_lt_of_le hq this)

theorem good_gen (q a t : Nat) (ha : 0 < a) (h2a : a + a < q) (hg : Nat.gcd t (4 * q) = 1) : good q a t = true := by
  have hq0 : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) h2a
  have haq : a < q := Nat.lt_of_le_of_lt (Nat.le_add_right a a) h2a
  have h4 : ∃ j, 4 * q * (a + a) = q * j := ⟨4 * (a + a), ((show 4*(q)*((a) + (a)) = (q)*(4*((a) + (a))) from NatNorm.sound [q, a] (.mul (.mul (.lit 4) (.var 0)) (.add (.var 1) (.var 1))) (.mul (.var 0) (.mul (.lit 4) (.add (.var 1) (.var 1)))) rfl))⟩
  have ⟨N, hN⟩ := decomp (t * a) q hq0
  show (!(Nat.beq ((t * a) % q) 0) && !(Nat.beq ((t * a) % q + (t * a) % q) q)) = true
  cases g1 : Nat.beq ((t * a) % q) 0 with
  | true =>
    have e := Nat.eq_of_beq_eq_true g1
    rw [e, Nat.zero_add] at hN
    have ⟨k, hk⟩ := euclid t (4 * q) q a hg ⟨N, hN⟩ ⟨4 * a, ((show 4*(q)*(a) = (q)*(4*(a)) from NatNorm.sound [q, a] (.mul (.mul (.lit 4) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.lit 4) (.var 1))) rfl))⟩
    exact absurd (not_dvd_small q a k ha haq hk) id
  | false =>
    cases g2 : Nat.beq ((t * a) % q + (t * a) % q) q with
    | false => rfl
    | true =>
      have e := Nat.eq_of_beq_eq_true g2
      have h1 : ∃ i, t * (a + a) = q * i := ⟨1 + 2 * N, by
        rw [((show (t)*((a) + (a)) = (t)*(a) + (t)*(a) from NatNorm.sound [t, a] (.mul (.var 0) (.add (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl)), hN,
          ((show ((t * a) % q) + (q)*(N) + (((t * a) % q) + (q)*(N)) = ((t * a) % q) + ((t * a) % q) + (q)*(2*(N)) from NatNorm.sound [(t * a) % q, q, N] (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.var 2)))) (.add (.add (.var 0) (.var 0)) (.mul (.var 1) (.mul (.lit 2) (.var 2)))) rfl)), e]
        exact ((show (q) + (q)*(2*(N)) = (q)*(1 + 2*(N)) from NatNorm.sound [q, N] (.add (.var 0) (.mul (.var 0) (.mul (.lit 2) (.var 1)))) (.mul (.var 0) (.add (.lit 1) (.mul (.lit 2) (.var 1)))) rfl))⟩
      have ⟨k, hk⟩ := euclid t (4 * q) q (a + a) hg h1 h4
      exact absurd (not_dvd_small q (a + a) k (Nat.lt_of_lt_of_le ha (Nat.le_add_right a a)) h2a hk) id

/-- **AP(a) + (m/2 + 4a, m − 8a) is balanced for every m = 4q and 0 < a, 2a < q.** -/
theorem ap_pair_bal_gen (q a b : Nat) (ha : 0 < a) (h2a : a + a < q) (hb : 8 * a + b = 4 * q) :
    bal (4 * q) [a, a + q, a + 2 * q, a + 3 * q, 2 * q + 4 * a, b] = true :=
  ap_pair_bal q a b (Nat.lt_of_le_of_lt (Nat.zero_le _) h2a) hb
    (filter_all _ _ (fun t hg => good_gen q a t ha h2a (Nat.eq_of_beq_eq_true hg)) _)

end APPairGen

#print axioms APPairGen.euclid_go
#print axioms APPairGen.euclid
#print axioms APPairGen.not_dvd_small
#print axioms APPairGen.good_gen
#print axioms APPairGen.ap_pair_bal_gen
