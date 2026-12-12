/-
  lang/Inf19mod24 — T43, cycle 211: infinitely many primes p ≡ 19 (mod 24).

  y = 3·(odd factorial of B) = 2t + 1, X = y² = 4V + 1 with V = t² + t = 3S + 2, N = 4X² − 2X + 1 = 64V² + 24V + 3 ≡ 19 (mod 24).
  (2X + 1)·N = 8X³ + 1 = 2u² + 1 with u = 2yX, so q | (2u + q)² + 2 with 2u + q odd and q ≡ 1 or 3 (mod 8) (Inf3mod8.allowed3);
  4N = (4X − 1)² + 3, so q ≡ 1 (mod 3) (Inf7mod24.allowed3); hence q ≡ 1 or 19 (mod 24), and N ≡ 19 forces a factor ≡ 19
  (Inf17mod24.has_gen). An odd q ≤ B divides y, hence X, hence N − X(16V + 2) = 1.
    odd_N, not3, combine, allowed19, cube_plus, key19, n19, hu19, bound19, main19, inf_19mod24
  The class 19 mod 24: split in ℚ(√−2) and ℚ(√−3), inert in ℚ(i).

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Inf17mod24
import lang.Inf3mod8

namespace Inf19mod24

open FTAChain ZMod InfSplit

/-- a prime factor of an odd N is odd. -/
theorem odd_N (l N k : Nat) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hdv : Dv (l + 1 + 1) N) (hN : N = 2 * k + 1) :
    ∃ s, l = 2 * s + 1 := by
  match EveryPrime.nat_even_odd l with
  | Or.inr h => exact h
  | Or.inl ⟨c, hc⟩ =>
    exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨c + 1, by rw [hc]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hdv
    match hdv with
    | ⟨w, hw⟩ => exact odd_not_dv2 k w (by rw [← hN, hw])

/-- 3 ∤ N when N ≡ 19 (mod 24). -/
theorem not3 (N a : Nat) (hN : N = a * 24 + 19) (h : Dv 3 N) : False := by
  match h with
  | ⟨w, hw⟩ =>
    have e := Inf7mod24.uniq_rem3 (a * 8 + 6) w 1 0 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.zero_lt_succ 2)
      (by rw [show (a * 8 + 6) * 3 + 1 = a * 24 + 19 by lib_nat, ← hN, hw]; lib_nat)
    exact Nat.noConfusion e

/-- q = 8b + r, r ∈ {1, 3}, 3 | q − 1 ⟹ q ≡ 1 or 19 (mod 24). -/
theorem combine (b r c : Nat) (hr : r = 1 ∨ r = 3) (h3 : b * 8 + r = c * 3 + 1) :
    ∃ e t, b * 8 + r = e * 24 + t ∧ (t = 1 ∨ t = 19) := by
  match Inf7mod24.mod3 b with
  | ⟨a, s, hb, hs⟩ =>
    have lt1 : 1 < 3 := Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
    have lt2 : 2 < 3 := Nat.lt_succ_self 2
    have lt0 : 1 < 3 := lt1
    cases hr with
    | inl h1 =>
      subst h1
      match s, hs with
      | 0, _ => exact ⟨a, 1, by rw [hb]; lib_nat, Or.inl rfl⟩
      | 1, _ =>
        exact absurd (Inf7mod24.uniq_rem3 (a * 8 + 3) c 0 1 (Nat.zero_lt_succ 2) lt0
          (by rw [← h3, hb]; lib_nat)) (fun e => Nat.noConfusion e)
      | 2, _ =>
        exact absurd (Inf7mod24.uniq_rem3 (a * 8 + 5) c 2 1 lt2 lt0
          (by rw [← h3, hb]; lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
      | s + 3, hs => exact absurd hs (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 s) h))
    | inr h3' =>
      subst h3'
      match s, hs with
      | 0, _ =>
        exact absurd (Inf7mod24.uniq_rem3 (a * 8 + 1) c 0 1 (Nat.zero_lt_succ 2) lt0
          (by rw [← h3, hb]; lib_nat)) (fun e => Nat.noConfusion e)
      | 1, _ =>
        exact absurd (Inf7mod24.uniq_rem3 (a * 8 + 3) c 2 1 lt2 lt0
          (by rw [← h3, hb]; lib_nat)) (fun e => Nat.noConfusion (Nat.succ.inj e))
      | 2, _ => exact ⟨a, 19, by rw [hb]; lib_nat, Or.inr rfl⟩
      | s + 3, hs => exact absurd hs (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 s) h))

/-- prime factors of N = 64V² + 24V + 3 with (8V + 3)N = 2u² + 1, N ≡ 19 (mod 24), are ≡ 1 or 19 (mod 24). -/
theorem allowed19 (V N u a l : Nat) (hN : N = 64 * V * V + 24 * V + 3) (hu : (8 * V + 3) * N = 2 * u * u + 1)
    (h19 : N = a * 24 + 19) (hq : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (hdv : Dv (l + 1 + 1) N) :
    ∃ c t, l + 1 + 1 = c * 24 + t ∧ (t = 1 ∨ t = 19) := by
  match odd_N l N (a * 12 + 9) hq hdv (by rw [h19]; lib_nat) with
  | ⟨s, hs⟩ =>
  -- mod 8: q | (2u + q)² + 2, 2u + q odd
  have hd2 : Dv (l + 1 + 1) ((2 * u + (l + 1 + 1)) * (2 * u + (l + 1 + 1)) + 2) := by
    match hdv with
    | ⟨w, hw⟩ =>
      exact ⟨2 * (8 * V + 3) * w + 4 * u + (l + 1 + 1), by
        have e : (2 * u + (l + 1 + 1)) * (2 * u + (l + 1 + 1)) + 2
            = 2 * (2 * u * u + 1) + (4 * u + (l + 1 + 1)) * (l + 1 + 1) := by lib_nat
        rw [e, ← hu, hw]; lib_nat⟩
  match Inf3mod8.allowed3 _ l ⟨u + s + 1, by rw [hs]; lib_nat⟩ hq hd2 with
  | ⟨b, r, hb, hr⟩ =>
  -- mod 3
  have hl2 : 2 ≤ l := by
    match l, hs with
    | 1, _ =>
      exfalso
      exact not3 N a h19 hdv
    | l + 2, _ => exact Nat.le_add_left 2 l
    | 0, hs0 => exact absurd hs0 (fun e => Nat.noConfusion e)
  match Inf7mod24.allowed3 l N (16 * V + 3) hq hl2 hdv (by rw [hN]; lib_nat) with
  | ⟨c, hc⟩ =>
    match combine b r c hr (by rw [← hb, show l + 1 + 1 = (l + 1) + 1 from rfl, hc]) with
    | ⟨e, t, he, ht⟩ => exact ⟨e, t, hb.trans he, ht⟩

/-- W + 2 = 4X ⟹ (2X + 1)(XW + 1) = 8X³ + 1. -/
theorem cube_plus (X W : Nat) (h : W + 2 = 4 * X) : (2 * X + 1) * (X * W + 1) = 8 * (X * X * X) + 1 := by
  apply LibInt.nadd_right_cancel ((2 * X + 1) * X * 2)
  calc (2 * X + 1) * (X * W + 1) + (2 * X + 1) * X * 2 = (2 * X + 1) * X * (W + 2) + (2 * X + 1) := by lib_nat
    _ = (2 * X + 1) * X * (4 * X) + (2 * X + 1) := by rw [h]
    _ = 8 * (X * X * X) + 1 + (2 * X + 1) * X * 2 := by lib_nat

/-- (8V + 3)(64V² + 24V + 3) = 8(4V + 1)³ + 1. -/
theorem key19 (V : Nat) : (8 * V + 3) * (64 * V * V + 24 * V + 3) = 8 * ((4 * V + 1) * (4 * V + 1) * (4 * V + 1)) + 1 := by
  have e1 : 8 * V + 3 = 2 * (4 * V + 1) + 1 := by lib_nat
  have e2 : 64 * V * V + 24 * V + 3 = (4 * V + 1) * (16 * V + 2) + 1 := by lib_nat
  rw [e1, e2]
  exact cube_plus (4 * V + 1) (16 * V + 2) (by lib_nat)

/-- V = 3S + 2 ⟹ 64V² + 24V + 3 ≡ 19 (mod 24). -/
theorem n19 (V S : Nat) (h : V = 3 * S + 2) : 64 * V * V + 24 * V + 3 = (6 * S * S + 8 * S + 2 + 2 * V * V + V) * 24 + 19 := by
  have e : 64 * V * V = 16 * V * V + 48 * V * V := by lib_nat
  rw [e]
  have e2 : 16 * V * V = (6 * S * S + 8 * S + 2) * 24 + 16 := by rw [h]; lib_nat
  rw [e2]
  have e3 : 48 * V * V = (2 * V * V) * 24 := by lib_nat
  rw [e3]; lib_nat

/-- (8V + 3)·N = 2u² + 1 with u = 2y³, y² = 4V + 1. -/
theorem hu19 (y V : Nat) (hX : y * y = 4 * V + 1) :
    (8 * V + 3) * (64 * V * V + 24 * V + 3) = 2 * (2 * y * (y * y)) * (2 * y * (y * y)) + 1 := by
  rw [key19]
  have e : 2 * (2 * y * (y * y)) * (2 * y * (y * y)) = 8 * ((y * y) * (y * y) * (y * y)) := by lib_nat
  rw [e, hX]

/-- q | y ⟹ q ∤ y²(16V + 2) + 1. -/
theorem bound19 (y V r Q : Nat) (hqy : y = (3 * r) * (Q + 1 + 1)) (hqN : Dv (Q + 1 + 1) ((y * y) * (16 * V + 2) + 1)) : False := by
  have h1 : Dv (Q + 1 + 1) ((y * y) * (16 * V + 2)) := ⟨3 * r * y * (16 * V + 2), by
    have e2 : y * y * (16 * V + 2) = 3 * r * (Q + 1 + 1) * y * (16 * V + 2) :=
      congrArg (fun z => z * y * (16 * V + 2)) hqy
    rw [e2]; lib_nat⟩
  exact dv_one_absurd Q (dv_sub (Q + 1) _ 1 h1 hqN)

theorem main19 (B y V S : Nat) (hX : y * y = 4 * V + 1) (hV : V = 3 * S + 2)
    (hyB : ∀ c, 2 * c + 1 ≤ B → ∃ r, y = (3 * r) * (2 * c + 1)) :
    ∃ c, (∀ d, Dv d (c * 24 + 19) → d = 1 ∨ d = c * 24 + 19) ∧ B < c * 24 + 19 := by
  have hN19 := n19 V S hV
  match Inf17mod24.has_gen 17 (64 * V * V + 24 * V + 3) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt
      (Nat.lt_succ_of_lt (Nat.lt_succ_self 19)))))
      (fun l hq hdv => allowed19 V _ _ _ l rfl (hu19 y V hX) hN19 hq hdv)
      _ _ (Nat.le_refl _) ⟨1, (Nat.one_mul _).symm⟩ ⟨_, hN19⟩ with
  | ⟨q, hq, ⟨c, hc⟩, hqN⟩ =>
    refine ⟨c, by rw [← hc]; exact hq, ?_⟩
    cases Nat.lt_or_ge B (c * 24 + 19) with
    | inl h => exact h
    | inr h =>
      exfalso
      have hc2 : q = 2 * (12 * c + 9) + 1 := by rw [hc]; lib_nat
      match hyB (12 * c + 9) (by rw [← hc2, hc]; exact h) with
      | ⟨r, hr⟩ =>
        have hNX : 64 * V * V + 24 * V + 3 = (y * y) * (16 * V + 2) + 1 := by rw [hX]; lib_nat
        have hq' : q = c * 24 + 17 + 1 + 1 := by rw [hc2]; lib_nat
        rw [hNX, hq'] at hqN
        exact bound19 y V r (c * 24 + 17) (by rw [hr, hc2.symm.trans hq']) hqN

/-- **Infinitely many primes p ≡ 19 (mod 24).** -/
theorem inf_19mod24 (B : Nat) : ∃ c, (∀ d, Dv d (c * 24 + 19) → d = 1 ∨ d = c * 24 + 19) ∧ B < c * 24 + 19 :=
  match Inf5mod8.ofac_odd B with
  | ⟨w, hw⟩ =>
    main19 B (3 * Inf5mod8.ofac B) ((3 * w + 1) * (3 * w + 1) + (3 * w + 1)) (3 * w * w + 3 * w)
      (by rw [hw]; lib_nat) (by lib_nat)
      (fun c h => match Inf5mod8.dv_ofac B c h with
        | ⟨r, hr⟩ => ⟨r, by rw [hr]; lib_nat⟩)

end Inf19mod24

#print axioms Inf19mod24.odd_N
#print axioms Inf19mod24.not3
#print axioms Inf19mod24.combine
#print axioms Inf19mod24.allowed19
#print axioms Inf19mod24.cube_plus
#print axioms Inf19mod24.key19
#print axioms Inf19mod24.n19
#print axioms Inf19mod24.hu19
#print axioms Inf19mod24.bound19
#print axioms Inf19mod24.main19
#print axioms Inf19mod24.inf_19mod24
