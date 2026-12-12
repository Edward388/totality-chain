/-
  lang/Inf5mod12 — T43, cycle 204: infinitely many primes p ≡ 5 (mod 12).

  x = g(B) = Π_{k ≤ B} (3k + 1)(3k + 2) (prime to 3, divisible by every n ≤ 3B + 2 with 3 ∤ n), N = 4x² + 1 ≡ 5 (mod 12).
  Every prime factor q has −1 = (2x)² a square, so q ≡ 1 (mod 4) (GaussSplit), and 3 ∤ q; hence q ≡ 1 or 5 (mod 12); the product
  is ≡ 5, so some factor is ≡ 5; a factor q = 12b + 5 ≤ B divides x (q = 3(4b + 1) + 2) and cannot divide N.
    uniq_r12, mod12m, cofactor5, g, g_mod3, dv_g, allowed5, has5, inf_5mod12
  With Inf1mod12, Inf7mod12, Inf11mod12: every unit class mod 12.

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Inf1mod12
import lang.ZetaAll3

namespace Inf5mod12

open FTAChain ZMod LibInt InfSplit
open LibRing (castZ castN)

theorem uniq_r12 (x y r c : Nat) (hr : r < 12) (hc : c < 12) (h : x * 12 + r = y * 12 + c) : r = c := by
  have big : ∀ x y r c : Nat, r < 12 → x < y → x * 12 + r = y * 12 + c → False := fun x y r c hr hxy h => by
    have h1 : x * 12 + r < (x + 1) * 12 := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
    have h2 : (x + 1) * 12 ≤ y * 12 := Nat.mul_le_mul_right 12 hxy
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
      have e' : Int.ofNat x * 12 + Int.ofNat r = Int.ofNat x * 12 + Int.ofNat c := this
      calc Int.ofNat r = (Int.ofNat x * 12 + Int.ofNat r) - Int.ofNat x * 12 := by lib_int
        _ = Int.ofNat c := by rw [e']; lib_int

/-- residue of n mod 8 as a case split. -/
theorem mod12m (n : Nat) : ∃ a r, n = a * 12 + r ∧ r < 12 :=
  match div_exists 11 n with
  | ⟨a, r, k, hn, hr⟩ => ⟨a, r, hn, Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by rw [show (12 : Nat) = 11 + 1 from rfl, ← hr]; exact Nat.succ_le_succ (Nat.le_add_right r k))⟩

theorem cofactor5 (b N' a : Nat) (h : (b * 12 + 1) * N' = a * 12 + 5) : ∃ c, N' = c * 12 + 5 :=
  match mod12m N' with
  | ⟨c, r, hc, hr⟩ => by
    have e : (b * 12 + 1) * N' = (b * 12 * c + b * r + c) * 12 + r := by rw [hc]; lib_nat
    rw [e] at h
    exact ⟨c, by rw [hc, uniq_r12 _ _ r 5 hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 5) (Nat.le_add_right 6 6)) h]⟩





/-- g B = Π_{k ≤ B} (3k + 1)(3k + 2): prime to 3, divisible by every n ≤ 3B + 2 with 3 ∤ n. -/
def g : Nat → Nat
  | 0 => 2
  | B + 1 => (3 * (B + 1) + 1) * (3 * (B + 1) + 2) * g B

theorem mul_mod3 (c G s t : Nat) (hc : c = 3 * s + 2) (hG : G * G = 3 * t + 1) :
    (c * G) * (c * G) = 3 * ((3 * s + 2) * (3 * s + 2) * t + 3 * s * s + 4 * s + 1) + 1 := by
  rw [show (c * G) * (c * G) = (c * c) * (G * G) by lib_nat, hG, hc]; lib_nat

theorem g_mod3 : ∀ B, ∃ t, g B * g B = 3 * t + 1
  | 0 => ⟨1, rfl⟩
  | B + 1 => match g_mod3 B with
    | ⟨t, ht⟩ => ⟨_, mul_mod3 _ _ (3 * (B + 1) * (B + 1) + 3 * (B + 1)) t (by lib_nat) ht⟩

theorem dv_g : ∀ B k, k ≤ B → Dv (3 * k + 1) (g B) ∧ Dv (3 * k + 2) (g B)
  | 0, k, hk => by
    match k, hk with
    | 0, _ => exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
  | B + 1, k, hk => by
    cases Nat.lt_or_ge k (B + 1) with
    | inl h =>
      match dv_g B k (Nat.le_of_lt_succ h) with
      | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        exact ⟨⟨(3 * (B + 1) + 1) * (3 * (B + 1) + 2) * u, by show _ * g B = _; rw [hu]; lib_nat⟩,
          ⟨(3 * (B + 1) + 1) * (3 * (B + 1) + 2) * v, by show _ * g B = _; rw [hv]; lib_nat⟩⟩
    | inr h =>
      have e : k = B + 1 := Nat.le_antisymm hk h
      subst e
      exact ⟨⟨(3 * (B + 1) + 2) * g B, by show _ * g B = _; lib_nat⟩, ⟨(3 * (B + 1) + 1) * g B, by show _ * g B = _; lib_nat⟩⟩

/-- prime factors of 4x² + 1 with x² ≡ 1 (mod 3) are ≡ 1 or 5 (mod 12). -/
theorem allowed5 (x l : Nat) (h3x : ∃ t, x * x = 3 * t + 1) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hdv : Dv (l + 1 + 1) (4 * x * x + 1)) : ∃ b t, l + 1 + 1 = b * 12 + t ∧ (t = 1 ∨ t = 5) := by
  have hy : (ring (l + 1)).mul (mk (l + 1) (2 * x)) (mk (l + 1) (2 * x)) = (ring (l + 1)).neg (ring (l + 1)).one := by
    apply DetChain.neg_unique
    rw [TwoPower.mk_mul, show (ring (l + 1)).one = mk (l + 1) 1 from rfl, PrimeOneModQ.mk_add,
      show 2 * x * (2 * x) + 1 = 4 * x * x + 1 by lib_nat]
    exact Subtype.ext (dv_md_zero (l + 1) _ hdv)
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc => by
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨r, hr⟩ => exact odd_not_dv2 (2 * x * x) r (by rw [← hr]; lib_nat)
  have h3 : ∀ c, l + 1 + 1 = 3 * c → False := fun c hc => by
    have e3 : l + 1 + 1 = 3 := by
      cases hq 3 ⟨c, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [e3] at hdv
    match hdv, h3x with
    | ⟨w, hw⟩, ⟨t, ht⟩ =>
      have hI : Int.ofNat w * 3 = 3 * (4 * Int.ofNat t + 1) + 2 :=
        (congrArg Int.ofNat hw).symm.trans (congrArg Int.ofNat (by rw [show (4 * x * x + 1) = 4 * (x * x) + 1 by lib_nat, ht]; lib_nat))
      exact EisenAp.three_ne_r (Int.ofNat w - (4 * Int.ofNat t + 1)) 2 (fun e => Nat.noConfusion e) (Nat.lt_succ_self 2)
        (by show _ = 2; rw [show 3 * (Int.ofNat w - (4 * Int.ofNat t + 1)) = Int.ofNat w * 3 - 3 * (4 * Int.ofNat t + 1) by lib_int, hI]; lib_int)
  match EveryPrime.nat_even_odd l with
  | Or.inl ⟨c, hc⟩ => exact absurd (by rw [hc]; lib_nat : l + 1 + 1 = 2 * (c + 1)) (fun e => hodd (c + 1) e)
  | Or.inr ⟨r, hr⟩ =>
    subst hr
    match EveryPrime.nat_even_odd r with
    | Or.inl ⟨k, hk⟩ => subst hk; exact absurd hy (GaussSplit.inert_three_mod_four k hq _)
    | Or.inr ⟨k, hk⟩ =>
      subst hk
      match ZetaAll3.mod3_cases k with
      | Or.inl ⟨d, hd⟩ => exact ⟨d, 5, by rw [hd]; lib_nat, Or.inr rfl⟩
      | Or.inr (Or.inl ⟨d, hd⟩) => exact absurd (by rw [hd]; lib_nat : 2 * (2 * k + 1) + 1 + 1 + 1 = 3 * (4 * d + 3)) (fun e => h3 _ e)
      | Or.inr (Or.inr ⟨d, hd⟩) => exact ⟨d + 1, 1, by rw [hd]; lib_nat, Or.inl rfl⟩

theorem has5 (x : Nat) (h3x : ∃ t, x * x = 3 * t + 1) : ∀ G N, N ≤ G → Dv N (4 * x * x + 1) → (∃ a, N = a * 12 + 5) →
    ∃ q, (∀ d, Dv d q → d = 1 ∨ d = q) ∧ (∃ b, q = b * 12 + 5) ∧ Dv q N
  | 0, N, hN, _, ⟨a, ha⟩ => absurd (ha ▸ hN) (fun h => Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_left _ _) h))
  | G + 1, N, hN, hN0, ⟨a, ha⟩ => by
    match lp_exists (a * 12 + 3) with
    | ⟨l, hl, hmin⟩ =>
    have hq := lp_prime _ l hl hmin
    have hlN : Dv (l + 1 + 1) N := by rw [ha]; exact hl
    match allowed5 x l h3x hq (dv_trans _ _ _ hlN hN0) with
    | ⟨b, t, hb, ht⟩ =>
      cases ht with
      | inr h5 => exact ⟨l + 1 + 1, hq, ⟨b, by rw [hb, h5]⟩, hlN⟩
      | inl h1 =>
        match hlN with
        | ⟨N', hN'⟩ =>
        match cofactor5 b N' a (by rw [← h1, ← hb, ← ha, hN']; lib_nat) with
        | ⟨c, hc⟩ =>
        have hlt : N' ≤ G := by
          have e : N = N' + (N' * (l + 1)) := by rw [hN']; lib_nat
          have h1' : 1 ≤ N' * (l + 1) := by rw [hc]; exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h1' N') (by rw [← e]; exact hN))
        have hN'0 : Dv N' (4 * x * x + 1) := dv_trans _ _ _ ⟨l + 1 + 1, by rw [hN']; lib_nat⟩ hN0
        match has5 x h3x G N' hlt hN'0 ⟨c, hc⟩ with
        | ⟨q, hq', hq5, hqN⟩ => exact ⟨q, hq', hq5, dv_trans q N' N hqN ⟨l + 1 + 1, by rw [hN']; lib_nat⟩⟩

/-- **Infinitely many primes p ≡ 5 (mod 12).** -/
theorem inf_5mod12 (B : Nat) : ∃ b, (∀ d, Dv d (b * 12 + 5) → d = 1 ∨ d = b * 12 + 5) ∧ B < b * 12 + 5 := by
  match g_mod3 B with
  | ⟨t, ht⟩ =>
  have hN : 4 * g B * g B + 1 = t * 12 + 5 := by rw [show 4 * g B * g B + 1 = 4 * (g B * g B) + 1 by lib_nat, ht]; lib_nat
  match has5 (g B) ⟨t, ht⟩ _ _ (Nat.le_refl _) ⟨1, by lib_nat⟩ ⟨t, hN⟩ with
  | ⟨q, hq, ⟨b, hb⟩, hqN⟩ =>
    refine ⟨b, by rw [← hb]; exact hq, ?_⟩
    rw [← hb]
    cases Nat.lt_or_ge B q with
    | inl h => exact h
    | inr h =>
      exfalso
      -- q = 12b + 5 = 3(4b + 1) + 2 ≤ B: q divides g B
      have hk : 4 * b + 1 ≤ B := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (show 4 * b + 1 + (8 * b + 4) = b * 12 + 5 by lib_nat))) (hb ▸ h)
      match (dv_g B (4 * b + 1) hk).2 with
      | ⟨r, hr⟩ =>
        have hr' : g B = r * q := by rw [hr, hb]; lib_nat
        have h1 : Dv q (4 * g B * g B) := ⟨4 * r * g B, by rw [hr']; lib_nat⟩
        have hq2 : q = (b * 12 + 4) + 1 := hb
        rw [hq2] at hqN h1
        exact dv_one_absurd (b * 12 + 3) (dv_sub (b * 12 + 4) _ 1 h1 hqN)

end Inf5mod12

#print axioms Inf5mod12.uniq_r12
#print axioms Inf5mod12.mod12m
#print axioms Inf5mod12.cofactor5
#print axioms Inf5mod12.g
#print axioms Inf5mod12.mul_mod3
#print axioms Inf5mod12.g_mod3
#print axioms Inf5mod12.dv_g
#print axioms Inf5mod12.allowed5
#print axioms Inf5mod12.has5
#print axioms Inf5mod12.inf_5mod12
