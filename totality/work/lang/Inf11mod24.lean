/-
  lang/Inf11mod24 — T43, cycle 213: infinitely many primes p ≡ 11 (mod 24).

  x = 100·m², m = Π_{k<B}(3k + 1)(3k + 2) (Inf17mod24.m3), P = x² + x − 1, D = 2x + 1 (D² = 4P + 5), M = 2(x² + x)² + 3 = D² + 2P²
  ≡ 11 (mod 24), M ≡ 3 (mod 5). Mod a prime factor q of M: P is invertible (q | P would give q | 5), −2 = (D/P)² and
  3 = −2(P + 1)² = (D(P + 1)/P)². So q ≡ 1 or 3 (mod 8) (negtwo_mod8, the body of Inf3mod8.allowed3 for any square root) and
  q ≡ ±1 (mod 12) (Sq3), hence q ≡ 1 or 11 (mod 24) (combine11), and M ≡ 11 forces a factor ≡ 11 (Inf17mod24.has_gen).
  q = 3k + 2 ≤ B divides m, hence x, hence x² + x, hence 3.
    dv5, negtwo_mod8, combine11, allowed11, xx_gen, m11, m5, bound11, x12_gen, xq_gen, r_gen, inf_11mod24
  The class 11 mod 24: split in ℚ(√−2, √3), inert in ℚ(i) and ℚ(√2).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Inf23mod24
import lang.Inf3mod8

namespace Inf11mod24

open FTAChain ZMod LibInt InfSplit Inf7mod8 Inf5mod8 TwoSupp
open Inf3mod8 (two_eq sq_rem rem_sq)

/-- the only divisor ≥ 2 of 5 is 5. -/
theorem dv5 (l : Nat) (h : Dv (l + 1 + 1) 5) : l + 1 + 1 = 5 := by
  match dv_le (l + 1 + 1) 4 h with
  | ⟨k, hk⟩ =>
    match l, h, hk with
    | 0, ⟨w, hw⟩, _ => exact absurd hw (fun e => odd_not_dv2 2 w e)
    | 1, ⟨w, hw⟩, _ =>
      exfalso
      exact Nat.noConfusion (Inf7mod24.uniq_rem3 1 w 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
        (by rw [show 1 * 3 + 2 = 5 from rfl, hw]; lib_nat))
    | 2, ⟨w, hw⟩, _ =>
      exfalso
      exact odd_not_dv2 2 (w * 2) (by rw [show 2 * 2 + 1 = 5 from rfl, hw]; lib_nat)
    | 3, _, _ => rfl
    | l + 4, _, hk =>
      exfalso
      have e : l + k + 1 + 5 = 0 + 5 := (show l + k + 1 + 5 = l + 4 + 1 + 1 + k by lib_nat).trans hk
      exact Nat.noConfusion (LibInt.nadd_right_cancel 5 e)

/-- −2 a square mod an odd prime q ⟹ q ≡ 1 or 3 (mod 8) (the body of Inf3mod8.allowed3 for any square root z). -/
theorem negtwo_mod8 (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hodd : ∀ c, l + 1 + 1 = 2 * c → False)
    (z : Zp (l + 1)) (hx : (ring (l + 1)).mul z z = (ring (l + 1)).neg ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one)) :
    ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 3) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  match mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 1, _ => exact ⟨b, 1, hb, Or.inl rfl⟩
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 3, _ => exact ⟨b, 3, hb, Or.inr rfl⟩
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 5, _ =>
      exfalso
      have hl : l = 2 * (2 * (2 * b) + 1) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
      subst hl
      match GaussSplit.split_one_mod_four (2 * b) hq with
      | ⟨i0, hi0⟩ =>
        have h2 : (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul (mk _ ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul i0 z).val)
            (mk _ ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul i0 z).val) = mk _ 2 := by
          rw [mk_val, two_eq]
          rw [show (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul i0 z) ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul i0 z)
              = (ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul i0 i0) ((ring (2 * (2 * (2 * b) + 1) + 1 + 1)).mul z z) by lib_ring,
            hi0, hx]
          lib_ring
        have e : (b + b + 1) + ((b + b + 1) + 0) + ((b + b + 1) + ((b + b + 1) + 0)) + 1 = 2 * (2 * (2 * b) + 1) + 1 + 1 + 1 := by lib_nat
        exact two_8m5 b (by rw [e]; exact hPr) ⟨_, by rw [e]; exact sq_rem _ _ h2⟩
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 7, _ =>
      exfalso
      have e : (b + b + 1) + ((b + b + 1) + 1) + ((b + b + 1) + ((b + b + 1) + 1)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      match two_8m7 b (by rw [e]; exact hPr) with
      | ⟨w0, hw0⟩ =>
        rw [e] at hw0
        have hw := rem_sq l w0 hw0
        rw [two_eq] at hw
        have hwn : mk (l + 1) w0 ≠ (ring (l + 1)).zero := fun e0 => by
          rw [e0, DetChain.mul_zero] at hw
          have h2 : Dv (l + 1 + 1) (1 + 1) := md_zero_dv (l + 1) 2 (by
            have := congrArg Subtype.val hw.symm
            rw [← two_eq] at this; exact this)
          match dv_le (l + 1 + 1) 1 h2 with
          | ⟨k, hk⟩ =>
            have h0 : l + k = 0 := Nat.succ.inj (Nat.succ.inj ((show l + k + 1 + 1 = l + 1 + 1 + k by lib_nat).trans hk))
            exact hodd 1 (by rw [(HasseDavenport.nat_sum_zero _ _ h0).1])
        have hinv := ZMod.inv_exists l hq _ hwn
        have hl : l = 2 * (2 * (2 * b + 1)) + 1 := Nat.succ.inj (Nat.succ.inj (hb.trans (by lib_nat)))
        subst hl
        apply GaussSplit.inert_three_mod_four (2 * b + 1) hq
          ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul z (Frobenius.pw (ring (2 * (2 * (2 * b + 1)) + 1 + 1)) (mk _ w0) (2 * (2 * (2 * b + 1)) + 1)))
        generalize Frobenius.pw (ring (2 * (2 * (2 * b + 1)) + 1 + 1)) (mk _ w0) (2 * (2 * (2 * b + 1)) + 1) = v at hinv ⊢
        rw [show (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul z v) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul z v)
            = (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul z z) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v v) by lib_ring,
          hx, ← hw]
        rw [show (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).neg ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul (mk _ w0) (mk _ w0))) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v v)
            = (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).neg ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v (mk _ w0)) ((ring (2 * (2 * (2 * b + 1)) + 1 + 1)).mul v (mk _ w0))) by lib_ring,
          hinv, (ring (2 * (2 * (2 * b + 1)) + 1 + 1)).one_mul]
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))


/-- q ≡ 1, 3 (mod 8) and q ≡ ±1 (mod 12) ⟹ q ≡ 1 or 11 (mod 24). -/
theorem combine11 (q b r s t : Nat) (h8 : q = b * 8 + r) (hr : r = 1 ∨ r = 3) (h12 : q = s * 12 + t) (ht : t = 1 ∨ t = 11) :
    ∃ e u, q = e * 24 + u ∧ (u = 1 ∨ u = 11) := by
  have hr8 : r < 8 := by
    cases hr with
    | inl h => rw [h]; exact Nat.le_of_ble_eq_true rfl
    | inr h => rw [h]; exact Nat.le_of_ble_eq_true rfl
  have bad : ∀ e c, c < 8 → q = e * 8 + c → r = c := fun e c hc h =>
    Inf7mod8.uniq_rem8 b e r c hr8 hc (h8.symm.trans h)
  cases ht with
  | inl h1 =>
    subst h1
    match EveryPrime.nat_even_odd s with
    | Or.inl ⟨e, he⟩ => exact ⟨e, 1, by rw [h12, he]; lib_nat, Or.inl rfl⟩
    | Or.inr ⟨e, he⟩ =>
      exfalso
      have h5 := bad (3 * e + 1) 5 (Nat.le_of_ble_eq_true rfl) (by rw [h12, he]; lib_nat)
      cases hr with
      | inl h => rw [h] at h5; exact Nat.noConfusion (Nat.succ.inj h5)
      | inr h => rw [h] at h5; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h5)))
  | inr h11 =>
    subst h11
    match EveryPrime.nat_even_odd s with
    | Or.inl ⟨e, he⟩ => exact ⟨e, 11, by rw [h12, he]; lib_nat, Or.inr rfl⟩
    | Or.inr ⟨e, he⟩ =>
      exfalso
      have h7 := bad (3 * e + 2) 7 (Nat.le_of_ble_eq_true rfl) (by rw [h12, he]; lib_nat)
      cases hr with
      | inl h => rw [h] at h7; exact Nat.noConfusion (Nat.succ.inj h7)
      | inr h => rw [h] at h7; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h7)))

/-- prime factors of M = 2(P + 1)² + 3 with D² = 4P + 5, M ≡ 11 (mod 24), 5 ∤ M are ≡ 1 or 11 (mod 24):
  D² + 2P² = M gives −2 = (D/P)², and 2(P + 1)² + 3 = M gives 3 = (D(P + 1)/P)². -/
theorem allowed11 (P D a c5 l : Nat) (hD : D * D = 4 * P + 5)
    (h11 : 2 * (P + 1) * (P + 1) + 3 = a * 24 + 11) (h5 : 2 * (P + 1) * (P + 1) + 3 = c5 * 5 + 3)
    (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hdv : Dv (l + 1 + 1) (2 * (P + 1) * (P + 1) + 3)) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 11) := by
  match Inf19mod24.odd_N l _ (a * 12 + 5) hq hdv (by rw [h11]; lib_nat) with
  | ⟨s, hs⟩ =>
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc =>
    odd_not_dv2 (s + 1) c (by rw [show 2 * (s + 1) + 1 = l + 1 + 1 by rw [hs]; lib_nat, hc]; lib_nat)
  have h3 : l + 1 + 1 ≠ 3 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ =>
      have := Inf7mod24.uniq_rem3 (a * 8 + 3) w 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
        (by rw [show (a * 8 + 3) * 3 + 2 = a * 24 + 11 by lib_nat, ← h11, hw]; lib_nat)
      exact Nat.noConfusion this
  have h5' : l + 1 + 1 ≠ 5 := fun e => by
    rw [e] at hdv
    match hdv with
    | ⟨w, hw⟩ =>
      have := Inf3mod8.uniq_rem 4 c5 w 3 0 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        (by show c5 * 5 + 3 = w * 5 + 0; rw [← h5, hw]; lib_nat)
      exact Nat.noConfusion this
  have hP0 : mk (l + 1) P ≠ (ring (l + 1)).zero := fun e => by
    have hqP : Dv (l + 1 + 1) P := md_zero_dv (l + 1) P (congrArg Subtype.val e)
    have hq5 : Dv (l + 1 + 1) 5 := dv_sub (l + 1) _ 5 (Inf17mod24.dv_mulr _ _ (2 * P + 4) hqP)
      (by rw [show P * (2 * P + 4) + 5 = 2 * (P + 1) * (P + 1) + 3 by lib_nat]; exact hdv)
    exact h5' (dv5 l hq5)
  have hv := ZMod.inv_exists l hq _ hP0
  generalize Frobenius.pw (ring (l + 1)) (mk (l + 1) P) l = v at hv
  have hM : (ring (l + 1)).add ((ring (l + 1)).mul (mk (l + 1) D) (mk (l + 1) D)) ((ring (l + 1)).mul (mk (l + 1) 2) ((ring (l + 1)).mul (mk (l + 1) P) (mk (l + 1) P))) = (ring (l + 1)).zero := by
    rw [TwoPower.mk_mul, TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add]
    exact Subtype.ext (dv_md_zero (l + 1) _ (by rw [show D * D + 2 * (P * P) = 2 * (P + 1) * (P + 1) + 3 by rw [hD]; lib_nat]; exact hdv))
  have hR : (ring (l + 1)).add (mk (l + 1) 3) ((ring (l + 1)).mul (mk (l + 1) 2) ((ring (l + 1)).mul (mk (l + 1) (P + 1)) (mk (l + 1) (P + 1)))) = (ring (l + 1)).zero := by
    rw [TwoPower.mk_mul, TwoPower.mk_mul, PrimeOneModQ.mk_add]
    exact Subtype.ext (dv_md_zero (l + 1) _ (by rw [show 3 + 2 * ((P + 1) * (P + 1)) = 2 * (P + 1) * (P + 1) + 3 by lib_nat]; exact hdv))
  have hDD := DetChain.neg_unique (ring (l + 1)) _ _ hM
  have hz : (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) ((ring (l + 1)).mul (mk (l + 1) D) v) = (ring (l + 1)).neg ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) := by
    rw [show (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) ((ring (l + 1)).mul (mk (l + 1) D) v) = (ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) (mk (l + 1) D)) ((ring (l + 1)).mul v v) by lib_ring, hDD,
      show (ring (l + 1)).mul ((ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) ((ring (l + 1)).mul (mk (l + 1) P) (mk (l + 1) P)))) ((ring (l + 1)).mul v v)
        = (ring (l + 1)).neg ((ring (l + 1)).mul (mk (l + 1) 2) ((ring (l + 1)).mul ((ring (l + 1)).mul v (mk (l + 1) P)) ((ring (l + 1)).mul v (mk (l + 1) P)))) by lib_ring, hv, Inf3mod8.two_eq]
    lib_ring
  have h3' := DetChain.neg_unique (ring (l + 1)) _ _ hR
  have hu : (ring (l + 1)).mul ((ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) (mk (l + 1) (P + 1))) ((ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) (mk (l + 1) (P + 1))) = Eisen.three l := by
    rw [show (ring (l + 1)).mul ((ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) (mk (l + 1) (P + 1))) ((ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) (mk (l + 1) (P + 1)))
        = (ring (l + 1)).mul ((ring (l + 1)).mul ((ring (l + 1)).mul (mk (l + 1) D) v) ((ring (l + 1)).mul (mk (l + 1) D) v)) ((ring (l + 1)).mul (mk (l + 1) (P + 1)) (mk (l + 1) (P + 1))) by lib_ring, hz,
      show (ring (l + 1)).mul ((ring (l + 1)).neg ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one)) ((ring (l + 1)).mul (mk (l + 1) (P + 1)) (mk (l + 1) (P + 1)))
        = (ring (l + 1)).neg ((ring (l + 1)).mul ((ring (l + 1)).add (ring (l + 1)).one (ring (l + 1)).one) ((ring (l + 1)).mul (mk (l + 1) (P + 1)) (mk (l + 1) (P + 1)))) by lib_ring, ← Inf3mod8.two_eq, ← h3']
    show mk (l + 1) (1 + 2) = _
    rw [← PrimeOneModQ.mk_add (l + 1) 1 2, Inf3mod8.two_eq]; rfl
  match negtwo_mod8 l hq hodd _ hz with
  | ⟨b, r, hb, hr⟩ =>
  have h12 : ∃ s' t, l + 1 + 1 = s' * 12 + t ∧ (t = 1 ∨ t = 11) := by
    subst hs
    match EveryPrime.nat_even_odd s with
    | Or.inl ⟨k, hk⟩ =>
      subst hk
      match Sq3.sq3_inert k hq h3 _ hu with
      | ⟨s', hs'⟩ => exact ⟨s', 11, hs', Or.inr rfl⟩
    | Or.inr ⟨k, hk⟩ =>
      subst hk
      match Sq3.sq3_split k hq _ hu with
      | ⟨s', hs'⟩ => exact ⟨s', 1, hs', Or.inl rfl⟩
  match h12 with
  | ⟨s', t, hs', ht⟩ => exact combine11 _ b r s' t hb hr hs' ht

/-- (Kt + 4)² + (Kt + 4) = K(Kt² + 9t) + 20 (K an atom; K = 12 below). -/
theorem xx_gen (K t : Nat) : (K * t + 4) * (K * t + 4) + (K * t + 4) = K * (K * t * t + 9 * t) + 20 := by lib_nat

/-- S = 3U + 2 ⟹ 2(4S)² + 3 ≡ 11 (mod 24). -/
theorem m11 (S U : Nat) (h : S = 3 * U + 2) : 2 * (4 * S) * (4 * S) + 3 = (4 * (3 * U * U + 4 * U + 1) + 1) * 24 + 11 := by
  have e1 : 2 * (4 * S) * (4 * S) + 3 = 32 * (S * S) + 3 := by lib_nat
  have e2 : S * S = 3 * (3 * U * U + 4 * U + 1) + 1 := by rw [h]; lib_nat
  rw [e1, e2]
  generalize 3 * U * U + 4 * U + 1 = V
  lib_nat

/-- 5 | x ⟹ 2(x² + x)² + 3 ≡ 3 (mod 5). -/
theorem m5 (x Z P : Nat) (hP : P + 1 = x * x + x) (hx : x = 5 * Z) :
    2 * (P + 1) * (P + 1) + 3 = (10 * ((5 * Z * Z + Z) * (5 * Z * Z + Z))) * 5 + 3 := by
  have e : P + 1 = 5 * (5 * Z * Z + Z) := by rw [hP, hx]; lib_nat
  rw [e]
  generalize 5 * Z * Z + Z = W
  lib_nat

/-- q | R ⟹ q ∤ 2R² + 3 for q = 24c + 11. -/
theorem bound11 (R r c : Nat) (hR : R = r * (c * 24 + 9 + 1 + 1)) (hM : Dv (c * 24 + 9 + 1 + 1) (2 * R * R + 3)) : False := by
  have h1 : Dv (c * 24 + 9 + 1 + 1) (2 * R * R) := ⟨2 * r * R, by
    have e : 2 * R * R = 2 * (r * (c * 24 + 9 + 1 + 1)) * R := congrArg (fun z => 2 * z * R) hR
    rw [e]; lib_nat⟩
  have h3 := dv_sub (c * 24 + 9 + 1) _ 3 h1 hM
  match dv_le _ 2 h3 with
  | ⟨k, hk⟩ =>
    have e : c * 24 + k + 7 + 1 = 0 :=
      Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show c * 24 + k + 7 + 1 + 1 + 1 + 1 = c * 24 + 9 + 1 + 1 + k by lib_nat).trans hk)))
    exact Nat.noConfusion e

theorem x12_gen (C : Nat) : 100 * (3 * C + 1) = 12 * (25 * C + 8) + 4 := by lib_nat

theorem xq_gen (m r Q x : Nat) (hX : 100 * (m * m) = x) (hr : m = r * Q) : x = (100 * r * m) * Q := by
  rw [← hX]
  have e : 100 * (m * m) = 100 * (r * Q * m) := congrArg (fun z => 100 * (z * m)) hr
  rw [e]; lib_nat

theorem r_gen (P x a Q : Nat) (hP : P + 1 = x * x + x) (hx : x = a * Q) : P + 1 = (a * (x + 1)) * Q := by
  rw [hP, show x * x + x = x * (x + 1) by lib_nat]
  have e : x * (x + 1) = a * Q * (x + 1) := congrArg (fun z => z * (x + 1)) hx
  rw [e]; lib_nat

/-- **Infinitely many primes p ≡ 11 (mod 24).** -/
theorem inf_11mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 11) → d = 1 ∨ d = c * 24 + 11) ∧ B < c * 24 + 11 := by
  match Inf17mod24.m3_sq B with
  | ⟨C, hC⟩ =>
  have hx12 : 100 * (Inf17mod24.m3 B * Inf17mod24.m3 B) = 12 * (25 * C + 8) + 4 := by rw [hC]; exact x12_gen C
  have hx5 : 100 * (Inf17mod24.m3 B * Inf17mod24.m3 B) = 5 * (20 * (Inf17mod24.m3 B * Inf17mod24.m3 B)) := by lib_nat
  generalize hX : 100 * (Inf17mod24.m3 B * Inf17mod24.m3 B) = x at hx12 hx5
  generalize 25 * C + 8 = t at hx12
  generalize 20 * (Inf17mod24.m3 B * Inf17mod24.m3 B) = Z at hx5
  have hS : x * x + x = 4 * (3 * (12 * t * t + 9 * t + 1) + 2) := by
    rw [hx12, xx_gen]
    generalize 12 * t * t + 9 * t = A
    lib_nat
  generalize 12 * t * t + 9 * t + 1 = U at hS
  have hP : 4 * (3 * U + 1) + 3 + 1 = x * x + x := by rw [hS]; lib_nat
  generalize hPd : 4 * (3 * U + 1) + 3 = P at hP
  have hD : (2 * x + 1) * (2 * x + 1) = 4 * P + 5 := by
    rw [show (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 by lib_nat, ← hP]; lib_nat
  have h11 : 2 * (P + 1) * (P + 1) + 3 = (4 * (3 * U * U + 4 * U + 1) + 1) * 24 + 11 := by
    rw [show P + 1 = 4 * (3 * U + 2) by rw [← hPd]; lib_nat]
    exact m11 _ U rfl
  have h5 := m5 x Z P hP hx5
  match Inf17mod24.has_gen 9 (2 * (P + 1) * (P + 1) + 3) (Nat.le_of_ble_eq_true rfl)
      (fun l hq hdv => allowed11 P (2 * x + 1) _ _ l hD h11 h5 hq hdv)
      _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩ ⟨_, h11⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    have hq' : q = c * 24 + 9 + 1 + 1 := by rw [hc]
    refine ⟨c, by rw [← hc]; exact hq, ?_⟩
    cases Nat.lt_or_ge B (c * 24 + 11) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hk : 8 * c + 3 < B := Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [show c * 24 + 11 = (8 * c + 3 + 1) + (16 * c + 7) by lib_nat]; exact Nat.le_add_right _ _)) h
      match Inf17mod24.m3_dv B (8 * c + 3) hk with
      | ⟨r, hr⟩ =>
        have hr' : Inf17mod24.m3 B = r * (c * 24 + 9 + 1 + 1) := by
          rw [hr, show 3 * (8 * c + 3) + 2 = c * 24 + 9 + 1 + 1 by lib_nat]
        have hxq := xq_gen _ r _ x hX hr'
        have hR := r_gen P x _ _ hP hxq
        rw [hq'] at hqN
        exact bound11 (P + 1) _ c hR hqN

end Inf11mod24

#print axioms Inf11mod24.dv5
#print axioms Inf11mod24.negtwo_mod8
#print axioms Inf11mod24.combine11
#print axioms Inf11mod24.allowed11
#print axioms Inf11mod24.xx_gen
#print axioms Inf11mod24.m11
#print axioms Inf11mod24.m5
#print axioms Inf11mod24.bound11
#print axioms Inf11mod24.x12_gen
#print axioms Inf11mod24.xq_gen
#print axioms Inf11mod24.r_gen
#print axioms Inf11mod24.inf_11mod24
