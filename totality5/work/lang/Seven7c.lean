/-
  lang/Seven7c — T43, cycle 397: **infinitely many primes p ≡ 6 (mod 7)** (Euclid-type, via f(X) = X³ + X² − 2X − 1).

  For j = 7·F + 5 with B! = F + 1, n = j + 2 = 7·B! and N₀ = f(n) = j³ + 7j² + 14j + 7 ≡ 6 (mod 7). Every prime factor q of N₀
  is odd, and f has the root n mod q, so (Seven7b.root7) 7 | q − 1, 7 | q + 1 or q = 7; q = 7 is impossible (N₀ ≡ 6), so
  q ≡ ±1 (mod 7). A product of primes ≡ 1 is ≡ 1, so N₀ has a prime factor ≡ 6; it does not divide n, hence exceeds B.
    uniq_rem7, mod7, cofactor7   residues mod 7
    seven_zero                   7 = 0 in 𝔽_q (q = 2m + 3) ⟹ q = 7
    allowed7                     q prime, q | N, N + (2n + 1) = n³ + n²  ⟹  q ≡ 1, q ≡ 6 (mod 7) or q = 7
    has6                         a prime factor ≡ 6 (mod 7) of every divisor N ≡ 6 of N₀ ≡ 6
    inf_6mod7                    ∀ B, ∃ prime p = 7b + 6 > B
  Lean 4 core only, proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import lang.Seven7b
import lang.Fp2Sqrt
import lang.PrimeOneModQ
import lang.TwoPower
import lang.Inf7mod8

namespace Seven

open FTAChain ZMod LibInt InfSplit

theorem uniq_rem7 (x y r c : Nat) (hr : r < 7) (hc : c < 7) (h : x * 7 + r = y * 7 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 7 → x < y → x * 7 + r = y * 7 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 7 + r < (x + 1) * 7 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 7 ≤ y * 7 := Nat.mul_le_mul_right 7 hxy
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h ▸ h1) (Nat.le_trans h2 (Nat.le_add_right _ _)))
  cases Nat.lt_or_ge x y with
  | inl hxy => exact absurd h (fun h' => big x y r c hr hxy h')
  | inr hxy =>
    cases Nat.lt_or_ge y x with
    | inl hyx => exact absurd h.symm (fun h' => big y x c r hc hyx h')
    | inr hyx =>
      have e : x = y := Nat.le_antisymm hyx hxy
      subst e
      apply Int.ofNat.inj
      have := congrArg Int.ofNat h
      have e' : Int.ofNat x * 7 + Int.ofNat r = Int.ofNat x * 7 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 7 + Int.ofNat r) - Int.ofNat x * 7 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

theorem mod7 (n : Nat) : ∃ a r, n = a * 7 + r ∧ r < 7 :=
  match div_exists 6 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (7 : Nat) = 6 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor7 (b N' a : Nat) (h : (b * 7 + 1) * N' = a * 7 + 6) : ∃ c, N' = c * 7 + 6 :=
  match mod7 N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 7 + 1) * N' = (b * 7 * c + b * r + c) * 7 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_rem7 _ _ r 6 hr (Nat.lt_succ_self 6) h]⟩

theorem seven_zero (m : Nat) (h : seven m = (ring (2 * m + 1 + 1)).zero) : 2 * m + 1 + 1 + 1 = 7 := by
  have e : seven m = mk (2 * m + 1 + 1) 7 := by
    rw [show mk (2 * m + 1 + 1) 7 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one by
      rw [show (ring (2 * m + 1 + 1)).zero = mk (2 * m + 1 + 1) 0 from rfl, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one,
        TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one, TwoPower.mk_add_one]]
    unfold seven; lib_ring
  rw [e] at h
  have h0 : md (2 * m + 1 + 1) 7 = 0 := congrArg Subtype.val h
  match m, h0 with
  | 0, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 1, h0 => exact absurd h0 (fun h' => Nat.noConfusion h')
  | 2, _ => rfl
  | k + 3, h0 =>
    rw [md_small _ 7 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 7) (by
      show 8 ≤ 2 * (k + 3) + 1 + 1 + 1
      exact Nat.le_trans (Nat.le_add_left 8 (2 * k + 1)) (Nat.le_of_eq (by lib_nat))))] at h0
    exact Nat.noConfusion h0

theorem allowed7 (n N l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hN : N + (n + n + 1) = n * n * n + n * n) (hdv : Dv (l + 1 + 1) N) :
    (∃ a, l + 1 + 1 = a * 7 + 1) ∨ (∃ a, l + 1 + 1 = a * 7 + 6) ∨ l + 1 + 1 = 7 := by
  rcases EveryPrime.nat_even_odd l with ⟨j, hj⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨j + 1, by rw [hj]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    obtain ⟨r, hr⟩ := hdv
    rw [hr] at hN
    rcases EveryPrime.nat_even_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hi] at hN
      exact odd_not_dv2 (r + 2 * i) (4 * i * i * i + 2 * i * i) (by rw [show (4 * i * i * i + 2 * i * i) * 2 = 2 * i * (2 * i) * (2 * i) + 2 * i * (2 * i) by lib_nat, ← hN]; lib_nat)
    · rw [hi] at hN
      exact odd_not_dv2 (r + 2 * i + 1) ((2 * i + 1) * (2 * i + 1) * (i + 1)) (by rw [show (2 * i + 1) * (2 * i + 1) * (i + 1) * 2 = (2 * i + 1) * (2 * i + 1) * (2 * i + 1) + (2 * i + 1) * (2 * i + 1) by lib_nat, ← hN]; lib_nat)
  · subst hm
    have hx : Seven.fr m (mk (2 * m + 1 + 1) n) = (ring (2 * m + 1 + 1)).zero := by
      have h1 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (mk (2 * m + 1 + 1) n) (mk (2 * m + 1 + 1) n)) (mk (2 * m + 1 + 1) n)) ((ring (2 * m + 1 + 1)).mul (mk (2 * m + 1 + 1) n) (mk (2 * m + 1 + 1) n)) = mk (2 * m + 1 + 1) (n * n * n + n * n) := by
        rw [TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add]
      have h2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (mk (2 * m + 1 + 1) n) (mk (2 * m + 1 + 1) n)) (ring (2 * m + 1 + 1)).one = mk (2 * m + 1 + 1) (n + n + 1) := by
        rw [PrimeOneModQ.mk_add, TwoPower.mk_add_one]
      have h0 : mk (2 * m + 1 + 1) N = (ring (2 * m + 1 + 1)).zero := Subtype.ext (by
        show md (2 * m + 1 + 1) N = md (2 * m + 1 + 1) 0
        rw [dv_md_zero _ N hdv]; rfl)
      have h3 : (ring (2 * m + 1 + 1)).add (mk (2 * m + 1 + 1) N) (mk (2 * m + 1 + 1) (n + n + 1)) = mk (2 * m + 1 + 1) (n * n * n + n * n) := by
        rw [PrimeOneModQ.mk_add, hN]
      rw [h0, ← h1, ← h2] at h3
      unfold Seven.fr
      generalize mk (2 * m + 1 + 1) n = x at h3
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x) ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x x) (ring (2 * m + 1 + 1)).one)) := by rw [h3]
        _ = (ring (2 * m + 1 + 1)).zero := by lib_ring
    rcases root7 m hq (Fp2Sqrt.two_ne m) _ hx with ⟨a, ha⟩ | ⟨a, ha⟩ | h7
    · exact Or.inl ⟨a, by rw [← ha]⟩
    · match a, ha with
      | 0, ha => exact absurd ha (fun h' => Nat.noConfusion h')
      | a + 1, ha => exact Or.inr (Or.inl ⟨a, Nat.succ.inj (by show 2 * m + 1 + 1 + 1 + 1 = a * 7 + 6 + 1; rw [ha, Nat.succ_mul])⟩)
    · exact Or.inr (Or.inr (seven_zero m h7))

/-- **A prime factor ≡ 6 (mod 7).** -/
theorem has6 (n N0 : Nat) (hN : N0 + (n + n + 1) = n * n * n + n * n) (h6 : ∃ c, N0 = c * 7 + 6) :
    ∀ G N, N ≤ G → Dv N N0 → (∃ a, N = a * 7 + 6) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 7 + 6) ∧ Dv q N
  | 0, N, hN', _, ⟨a, ha⟩ => absurd (ha ▸ hN') (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hNG, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 7 + 4) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    have hlN0 := dv_trans _ _ _ hlN hN0
    rcases allowed7 n N0 l hq hN hlN0 with ⟨b, hb⟩ | ⟨b, hb⟩ | h7
    · match hlN with
      | ⟨N', hN'⟩ =>
      match cofactor7 b N' a (by rw [← hb, ← ha, hN']; lib_nat) with
      | ⟨c, hc⟩ =>
      have hlt : N' ≤ G := by
        have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
        have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hNG))
      have hN'0 : Dv N' N0 := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
      match has6 n N0 hN h6 G N' hlt hN'0 ⟨c, hc⟩ with
      | ⟨q, hq', hq6, hqN⟩ => exact ⟨q, hq', hq6, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩
    · exact ⟨l + 1 + 1, hq, ⟨b, hb⟩, hlN⟩
    · exfalso
      obtain ⟨c, hc⟩ := h6
      obtain ⟨r, hr⟩ := hlN0
      rw [h7] at hr
      exact absurd (uniq_rem7 c r 6 0 (Nat.lt_succ_self 6) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 6) (Nat.le_refl 7))
        (by rw [← hc, hr]; rfl)) (fun h' => Nat.noConfusion h')

/-- **Infinitely many primes p ≡ 6 (mod 7).** -/
theorem inf_6mod7 (B : Nat) : ∃ b, (∀ d, Dv d (b * 7 + 6) → d = 1 ∨ d = b * 7 + 6) ∧ B < b * 7 + 6 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hN : (7 * f + 5) * (7 * f + 5) * (7 * f + 5) + 7 * ((7 * f + 5) * (7 * f + 5)) + 14 * (7 * f + 5) + 7
      + ((7 * f + 5 + 2) + (7 * f + 5 + 2) + 1) = (7 * f + 5 + 2) * (7 * f + 5 + 2) * (7 * f + 5 + 2) + (7 * f + 5 + 2) * (7 * f + 5 + 2) := by
    generalize 7 * f + 5 = j; lib_nat
  have h6 : ∃ c, (7 * f + 5) * (7 * f + 5) * (7 * f + 5) + 7 * ((7 * f + 5) * (7 * f + 5)) + 14 * (7 * f + 5) + 7 = c * 7 + 6 := by
    have e1 : (7 * f + 5) * (7 * f + 5) = 7 * (7 * f * f + 10 * f + 3) + 4 := by lib_nat
    have e2 : (7 * f + 5) * (7 * f + 5) * (7 * f + 5) = 7 * (7 * (7 * f * f + 10 * f + 3) * f + 5 * (7 * f * f + 10 * f + 3) + 4 * f + 2) + 6 := by
      rw [e1]; generalize 7 * f * f + 10 * f + 3 = u; lib_nat
    rw [e2]
    exact ⟨7 * (7 * f * f + 10 * f + 3) * f + 5 * (7 * f * f + 10 * f + 3) + 4 * f + 2 + (7 * f + 5) * (7 * f + 5) + 2 * (7 * f + 5) + 1, by
      generalize 7 * (7 * f * f + 10 * f + 3) * f + 5 * (7 * f * f + 10 * f + 3) + 4 * f + 2 = v
      generalize 7 * f + 5 = j; lib_nat⟩
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 = (7 * f + 5) * (7 * f + 5) * (7 * f + 5) + 7 * ((7 * f + 5) * (7 * f + 5)) + 14 * (7 * f + 5) + 7 := ⟨_, rfl⟩
  rw [← hN0] at hN h6
  match h6 with
  | ⟨c, hc⟩ =>
  match has6 (7 * f + 5 + 2) N0 hN ⟨c, hc⟩ N0 N0 (Nat.le_refl _) (dv_refl _) ⟨c, hc⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B q (by rw [hb]; exact Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        have hn : Dv q (7 * f + 5 + 2) := ⟨7 * r, by
          rw [show 7 * f + 5 + 2 = 7 * (f + 1) by lib_nat, ← hf, hr]; lib_nat⟩
        obtain ⟨s, hs⟩ := hn
        have hq1 : q = (b * 7 + 5) + 1 := hb
        rw [hq1] at hqN hs
        have hsum : Dv (b * 7 + 5 + 1) (N0 + ((7 * f + 5 + 2) + (7 * f + 5 + 2) + 1)) := by
          rw [hN, hs]; exact ⟨s * (b * 7 + 5 + 1) * s * (b * 7 + 5 + 1) * s + s * (b * 7 + 5 + 1) * s, by generalize b * 7 + 5 + 1 = q; lib_nat⟩
        have h1 := dv_sub (b * 7 + 5) _ _ hqN hsum
        have h2 : Dv (b * 7 + 5 + 1) ((7 * f + 5 + 2) + (7 * f + 5 + 2)) := ⟨s + s, by rw [hs]; lib_nat⟩
        exact dv_one_absurd (b * 7 + 4) (dv_sub (b * 7 + 5) _ 1 h2 h1)

end Seven

#print axioms Seven.uniq_rem7
#print axioms Seven.mod7
#print axioms Seven.cofactor7
#print axioms Seven.seven_zero
#print axioms Seven.allowed7
#print axioms Seven.has6
#print axioms Seven.inf_6mod7
