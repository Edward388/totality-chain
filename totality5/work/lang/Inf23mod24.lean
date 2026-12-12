/-
  lang/Inf23mod24 — T43, cycle 212: infinitely many primes p ≡ 23 (mod 24).

  x = 12·B!, W = x² + x − 3, M = 2W² + 8W + 5 = 2x⁴ + 4x³ − 2x² − 4x − 1 = −(x⁴ − 4x²y² + y⁴) at y = x + 1, M ≡ 23 (mod 24).
  With D = 2x + 1 (D² = 4W + 13) and T = 2D(W + 1):  T² = 2 + M(8W + 10),  ((W + 2)T)² = 3 + M(1 + (W + 2)²(8W + 10)).
  So 2 and 3 are squares mod every prime factor q of M: q ≡ ±1 (mod 8) (TwoSupp) and q ≡ ±1 (mod 12) (Sq3), hence q ≡ ±1 (mod 24);
  M ≡ −1 forces a factor ≡ 23 (Inf17mod24.has_gen). q ≤ B divides x, hence M + 1 = 2x(x + 1)(W + 1), hence 1.
    not3', two_mod8, combine23, t_sq, s_sq, allowed23, hx_gen, m_gen, m23, bound23, inf_23mod24
  The class −1 mod 24: split in ℚ(√2, √3) = ℚ(ζ₂₄)⁺, inert in ℚ(i). x⁴ − 4x² + 1 is the minimal polynomial of 2cos(π/12).

  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Inf19mod24
import lang.Inf11mod12
import lang.Sq3

namespace Inf23mod24

open FTAChain ZMod InfSplit TwoSupp
open LibRing (castZ castN)

theorem not3' (N a : Nat) (hN : N = a * 24 + 23) (h : Dv 3 N) : False := by
  match h with
  | ⟨w, hw⟩ =>
    have e := Inf7mod24.uniq_rem3 (a * 8 + 7) w 2 0 (Nat.lt_succ_self 2) (Nat.zero_lt_succ 2)
      (by rw [show (a * 8 + 7) * 3 + 2 = a * 24 + 23 by lib_nat, ← hN, hw]; lib_nat)
    exact Nat.noConfusion e

/-- 2 a square mod an odd prime q ⟹ q ≡ ±1 (mod 8). -/
theorem two_mod8 (l t : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1)
    (hodd : ∀ c, l + 1 + 1 = 2 * c → False) (hsq : rem (l + 1 + 1) (t * t) = rem (l + 1 + 1) 2) :
    ∃ b r, l + 1 + 1 = b * 8 + r ∧ (r = 1 ∨ r = 7) := by
  have hPr : Pr (l + 1 + 1) := ⟨⟨l, rfl⟩, hq⟩
  match Inf7mod8.mod8 (l + 1 + 1) with
  | ⟨b, r, hb, hr⟩ =>
    match r, hr with
    | 0, _ => exact absurd hb (fun e => hodd (4 * b) (by rw [e]; lib_nat))
    | 1, _ => exact ⟨b, 1, hb, Or.inl rfl⟩
    | 2, _ => exact absurd hb (fun e => hodd (4 * b + 1) (by rw [e]; lib_nat))
    | 3, _ =>
      exfalso
      have e : (b + b) + ((b + b) + 1) + ((b + b) + ((b + b) + 1)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      exact two_8m3 b (by rw [e]; exact hPr) ⟨t, by rw [e]; exact hsq⟩
    | 4, _ => exact absurd hb (fun e => hodd (4 * b + 2) (by rw [e]; lib_nat))
    | 5, _ =>
      exfalso
      have e : (b + b + 1) + ((b + b + 1) + 0) + ((b + b + 1) + ((b + b + 1) + 0)) + 1 = l + 1 + 1 := by rw [hb]; lib_nat
      exact two_8m5 b (by rw [e]; exact hPr) ⟨t, by rw [e]; exact hsq⟩
    | 6, _ => exact absurd hb (fun e => hodd (4 * b + 3) (by rw [e]; lib_nat))
    | 7, _ => exact ⟨b, 7, hb, Or.inr rfl⟩
    | r + 8, hr => exact absurd hr (fun h => Nat.lt_irrefl 8 (Nat.lt_of_le_of_lt (Nat.le_add_left 8 r) h))

/-- q ≡ ±1 (mod 8) and q ≡ ±1 (mod 12) ⟹ q ≡ ±1 (mod 24). -/
theorem combine23 (q b r s t : Nat) (h8 : q = b * 8 + r) (hr : r = 1 ∨ r = 7) (h12 : q = s * 12 + t) (ht : t = 1 ∨ t = 11) :
    ∃ e u, q = e * 24 + u ∧ (u = 1 ∨ u = 23) := by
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
      | inr h => rw [h] at h5; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h5)))))
  | inr h11 =>
    subst h11
    match EveryPrime.nat_even_odd s with
    | Or.inr ⟨e, he⟩ => exact ⟨e, 23, by rw [h12, he]; lib_nat, Or.inr rfl⟩
    | Or.inl ⟨e, he⟩ =>
      exfalso
      have h3 := bad (3 * e + 1) 3 (Nat.le_of_ble_eq_true rfl) (by rw [h12, he]; lib_nat)
      cases hr with
      | inl h => rw [h] at h3; exact Nat.noConfusion (Nat.succ.inj h3)
      | inr h => rw [h] at h3; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h3)))

/-- D² = 4W + 13 ⟹ (2D(W + 1))² = 2 + (2W² + 8W + 5)(8W + 10). -/
theorem t_sq (D W : Nat) (hD : D * D = 4 * W + 13) :
    (2 * D * (W + 1)) * (2 * D * (W + 1)) = 2 + (2 * W * W + 8 * W + 5) * (8 * W + 10) := by
  have e : (2 * D * (W + 1)) * (2 * D * (W + 1)) = 4 * (D * D) * ((W + 1) * (W + 1)) := by lib_nat
  rw [e, hD]; lib_nat

/-- T² = 2 + MK, 2A² = M + 3 ⟹ (AT)² = 3 + M(1 + A²K). -/
theorem s_sq (A T M K : Nat) (hT : T * T = 2 + M * K) (hA : 2 * (A * A) = M + 3) :
    (A * T) * (A * T) = 3 + M * (1 + A * A * K) := by
  have e : (A * T) * (A * T) = (A * A) * (T * T) := by lib_nat
  rw [e, hT]
  calc A * A * (2 + M * K) = 2 * (A * A) + M * (A * A * K) := by lib_nat
    _ = M + 3 + M * (A * A * K) := by rw [hA]
    _ = 3 + M * (1 + A * A * K) := by lib_nat

/-- prime factors of M = 2W² + 8W + 5 with D² = 4W + 13, M ≡ 23 (mod 24), are ≡ ±1 (mod 24). -/
theorem allowed23 (W D a l : Nat) (hD : D * D = 4 * W + 13) (h23 : 2 * W * W + 8 * W + 5 = a * 24 + 23)
    (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hdv : Dv (l + 1 + 1) (2 * W * W + 8 * W + 5)) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 23) := by
  match Inf19mod24.odd_N l _ (a * 12 + 11) hq hdv (by rw [h23]; lib_nat) with
  | ⟨s, hs⟩ =>
  have hodd : ∀ c, l + 1 + 1 = 2 * c → False := fun c hc =>
    odd_not_dv2 (s + 1) c (by rw [show 2 * (s + 1) + 1 = l + 1 + 1 by rw [hs]; lib_nat, hc]; lib_nat)
  have h3 : l + 1 + 1 ≠ 3 := fun e => not3' _ a h23 (e ▸ hdv)
  match hdv with
  | ⟨w, hw⟩ =>
  have hT := t_sq D W hD
  have hsq : rem (l + 1 + 1) ((2 * D * (W + 1)) * (2 * D * (W + 1))) = rem (l + 1 + 1) 2 := by
    rw [hT, hw, show 2 + w * (l + 1 + 1) * (8 * W + 10) = (w * (8 * W + 10)) * (l + 1 + 1) + 2 by lib_nat]
    exact rem_add_mul (l + 1) 2 (w * (8 * W + 10))
  match two_mod8 l _ hq hodd hsq with
  | ⟨b, r, hb, hr⟩ =>
  have hS := s_sq (W + 2) _ _ _ hT (by lib_nat)
  rw [hw] at hS
  have h12 : ∃ s' t, l + 1 + 1 = s' * 12 + t ∧ (t = 1 ∨ t = 11) := by
    subst hs
    have hu : (ring (2 * s + 1 + 1)).mul (castZ (ring (2 * s + 1 + 1)) (Int.ofNat ((W + 2) * (2 * D * (W + 1)))))
        (castZ (ring (2 * s + 1 + 1)) (Int.ofNat ((W + 2) * (2 * D * (W + 1))))) = Eisen.three (2 * s + 1) := by
      have hn : (W + 2) * (2 * D * (W + 1)) * ((W + 2) * (2 * D * (W + 1)))
          = (w * (1 + (W + 2) * (W + 2) * (8 * W + 10))) * (2 * s + 1 + 1 + 1) + 3 := by rw [hS]; lib_nat
      have hI : Int.ofNat ((W + 2) * (2 * D * (W + 1))) * Int.ofNat ((W + 2) * (2 * D * (W + 1)))
          = Int.ofNat (w * (1 + (W + 2) * (W + 2) * (8 * W + 10))) * Int.ofNat (2 * s + 1 + 1 + 1) + 3 := congrArg Int.ofNat hn
      rw [← HasseDavenport.castZ_mul, hI, IntCast.castZ_add, HasseDavenport.castZ_mul, CubeAp.castP, DetChain.mul_zero,
        (ring (2 * s + 1 + 1)).zero_add, Inf11mod12.castZ3]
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
  | ⟨s', t, hs', ht⟩ => exact combine23 _ b r s' t hb hr hs' ht

/-- x = K(f + 1): x² + x = K·J + K, J = Kf² + (2K + 1)f + K (K an atom; K = 12 below). -/
theorem hx_gen (K f : Nat) : (K * (f + 1)) * (K * (f + 1)) + K * (f + 1) = K * (K * f * f + (2 * K + 1) * f + K) + K := by lib_nat

/-- 2(Kj + 9)² + 8(Kj + 9) + 5 = (Kj² + 22j)·2K + 239 (K an atom). -/
theorem m_gen (K j : Nat) : 2 * (K * j + 9) * (K * j + 9) + 8 * (K * j + 9) + 5 = (K * j * j + 22 * j) * (2 * K) + 239 := by lib_nat

/-- W = 12j + 9 ⟹ 2W² + 8W + 5 ≡ 23 (mod 24). -/
theorem m23 (W j : Nat) (h : W = 12 * j + 9) : 2 * W * W + 8 * W + 5 = (12 * j * j + 22 * j + 9) * 24 + 23 := by
  rw [h, m_gen]
  generalize 12 * j * j + 22 * j = A
  lib_nat

/-- q | x ⟹ q ∤ 2W² + 8W + 5 when W + 3 = x² + x. -/
theorem bound23 (x W r Q : Nat) (hx : x = r * (Q + 1 + 1)) (hW : W + 3 = x * x + x)
    (hqM : Dv (Q + 1 + 1) (2 * W * W + 8 * W + 5)) : False := by
  have e1 : 2 * W * W + 8 * W + 5 + 1 = x * (2 * (x + 1) * (W + 1)) := by
    rw [show 2 * W * W + 8 * W + 5 + 1 = 2 * (W + 3) * (W + 1) by lib_nat, hW]; lib_nat
  have h1 : Dv (Q + 1 + 1) (2 * W * W + 8 * W + 5 + 1) := ⟨r * (2 * (x + 1) * (W + 1)), by
    rw [e1]
    have e2 : x * (2 * (x + 1) * (W + 1)) = r * (Q + 1 + 1) * (2 * (x + 1) * (W + 1)) :=
      congrArg (fun z => z * (2 * (x + 1) * (W + 1))) hx
    rw [e2]; lib_nat⟩
  exact dv_one_absurd Q (dv_sub (Q + 1) _ 1 hqM h1)

/-- **Infinitely many primes p ≡ 23 (mod 24).** -/
theorem inf_23mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 23) → d = 1 ∨ d = c * 24 + 23) ∧ B < c * 24 + 23 := by
  match fac_pos B with
  | ⟨f, hf⟩ =>
  have hW := hx_gen 12 f
  generalize hX : 12 * (f + 1) = x at hW
  generalize hJ : 12 * f * f + (2 * 12 + 1) * f + 12 = j at hW
  have hW' : (12 * j + 9) + 3 = x * x + x := hW.symm
  generalize hWd : 12 * j + 9 = W at hW'
  have hD : (2 * x + 1) * (2 * x + 1) = 4 * W + 13 := by
    rw [show (2 * x + 1) * (2 * x + 1) = 4 * (x * x + x) + 1 by lib_nat, ← hW']; lib_nat
  have h23 := m23 W j hWd.symm
  match Inf17mod24.has_gen 21 (2 * W * W + 8 * W + 5) (Nat.le_of_ble_eq_true rfl)
      (fun l hq hdv => allowed23 W (2 * x + 1) _ l hD h23 hq hdv)
      _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩ ⟨_, h23⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    have hq' : q = c * 24 + 21 + 1 + 1 := by rw [hc]
    refine ⟨c, by rw [← hc]; exact hq, ?_⟩
    cases Nat.lt_or_ge B (c * 24 + 23) with
    | inl h => exact h
    | inr h =>
      exfalso
      match dv_fac B (c * 24 + 23) (Nat.le_add_left 1 _) h with
      | ⟨r, hr⟩ =>
        rw [hq'] at hqN
        exact bound23 x W (12 * r) (c * 24 + 21) (by rw [← hX, ← hf, hr]; lib_nat) hW' hqN

end Inf23mod24

#print axioms Inf23mod24.not3'
#print axioms Inf23mod24.two_mod8
#print axioms Inf23mod24.combine23
#print axioms Inf23mod24.t_sq
#print axioms Inf23mod24.s_sq
#print axioms Inf23mod24.allowed23
#print axioms Inf23mod24.hx_gen
#print axioms Inf23mod24.m_gen
#print axioms Inf23mod24.m23
#print axioms Inf23mod24.bound23
#print axioms Inf23mod24.inf_23mod24
