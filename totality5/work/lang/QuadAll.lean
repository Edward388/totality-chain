/-
  lang/QuadAll — T43, cycle 36: Artin reciprocity for every quadratic field ℚ(√a), a ≥ 1.

  For odd primes p, p' not dividing a with p' ≡ p (mod 4a):  (a/p') = (a/p).
    leg_one        (1/p) = 1
    two_period     (2/p) depends only on p mod 8           (TwoSupp.two_sq_iff)
    odd_prime_form a prime q ≠ 2 is g + g + 1
    leg_period     (a/p) depends only on p mod 4a          (strong induction on a: least prime factor q, a = q a',
                   LegMul.legB_mul, QuadPeriod.legB_mod_4q for odd q, two_period for q = 2)
  So p ↦ (a/p) is a Dirichlet character mod 4a: the Frobenius of p in ℚ(√a)/ℚ depends only on p mod 4a — GL1
  reciprocity for all real quadratic fields (with GaussSplit for −1, all quadratic fields ℚ(√±a)).

  Lean 4 core only, proofs by hand (lib/Semi's lib_nat for Nat identities), no axioms.
-/
import lang.LegMul
import lang.TwoSupp
import lib.Semi

namespace QuadAll

open FTAChain QRChain

theorem bool_eq {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h2 rfl) (fun e => Bool.noConfusion e)
  · exact absurd (h1 rfl) (fun e => Bool.noConfusion e)
  · rfl

theorem leg_one (h : Nat) : legB (h + h + 1) 1 = true :=
  (legB_iff (h + h) 1).mpr ⟨1, rfl⟩

/-- **(2/p) depends only on p mod 8.** -/
theorem two_period (h K : Nat) (h1 : 1 ≤ h) (hp : Pr (h + h + 1)) (hp' : Pr ((h + K * 4) + (h + K * 4) + 1)) :
    legB ((h + K * 4) + (h + K * 4) + 1) 2 = legB (h + h + 1) 2 := by
  match (par_split h).1, (par_split h).2 with
  | f0, f1 =>
    -- h = n + (n + r)
    have rep : ∃ n r, r ≤ 1 ∧ h = n + (n + r) := by
      cases hpar : par h with
      | false => match f0 hpar with | ⟨k, hk⟩ => exact ⟨k, 0, Nat.zero_le 1, hk⟩
      | true => match f1 hpar with | ⟨k, hk⟩ => exact ⟨k, 1, Nat.le_refl 1, by rw [hk]; lib_nat⟩
    match rep with
    | ⟨n, r, hr, hn⟩ =>
      have hn' : h + K * 4 = (n + K * 2) + ((n + K * 2) + r) := by rw [hn]; lib_nat
      have i1 := TwoSupp.two_sq_iff n r hr (hn ▸ h1) (hn ▸ hp)
      have i2 := TwoSupp.two_sq_iff (n + K * 2) r hr (hn' ▸ Nat.le_trans h1 (Nat.le_add_right h _)) (hn' ▸ hp')
      have hpar : par (n + K * 2 + r) = par (n + r) := by
        rw [show n + K * 2 + r = (n + r) + (K + K) by lib_nat, par_add, par_double]
        cases par (n + r) <;> rfl
      rw [hpar] at i2
      apply bool_eq
      · intro t
        apply (legB_iff (h + h) 2).mpr
        have a1 := (legB_iff ((h + K * 4) + (h + K * 4)) 2).mp t
        rw [hn'] at a1
        have := i1.mpr (i2.mp a1)
        rw [← hn] at this
        exact this
      · intro t
        apply (legB_iff ((h + K * 4) + (h + K * 4)) 2).mpr
        have a1 := (legB_iff (h + h) 2).mp t
        rw [hn] at a1
        have := i2.mpr (i1.mp a1)
        rw [← hn'] at this
        exact this

theorem odd_prime_form (l : Nat) (hq : ∀ d, Dv d (l + 1 + 1 + 1) → d = 1 ∨ d = l + 1 + 1 + 1) :
    ∃ g, l + 1 + 1 + 1 = g + g + 1 := by
  cases hpar : par (l + 1 + 1 + 1) with
  | true => match (par_split _).2 hpar with | ⟨g, hg⟩ => exact ⟨g, hg⟩
  | false =>
    exfalso
    match (par_split _).1 hpar with
    | ⟨k, hk⟩ =>
      cases hq 2 ⟨k, by rw [hk]; lib_nat⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e =>
        have : l + 1 = 0 := Nat.succ.inj (Nat.succ.inj e.symm)
        exact Nat.noConfusion this

theorem not_dv_of_mul (p a b : Nat) (h : ¬ Dv p (a * b)) : ¬ Dv p a := fun ⟨c, e⟩ =>
  h ⟨c * b, by rw [e]; lib_nat⟩

/-- **(a/p) depends only on p mod 4a.** -/
theorem leg_period : ∀ F a, a ≤ F → 1 ≤ a → ∀ h h' k, Pr (h + h + 1) → Pr (h' + h' + 1) →
    ¬ Dv (h + h + 1) a → ¬ Dv (h' + h' + 1) a → h' + h' + 1 = h + h + 1 + 4 * a * k →
    legB (h' + h' + 1) a = legB (h + h + 1) a
  | _, 0, _, h1, _, _, _, _, _, _, _, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | _, 1, _, _, h, h', _, _, _, _, _, _ => by rw [leg_one, leg_one]
  | 0, i + 2, hF, _, _, _, _, _, _, _, _, _ => absurd hF (Nat.not_succ_le_zero _)
  | F + 1, i + 2, hF, _, h, h', k, hp, hp', ha, ha', e => by
    match lp_exists i with
    | ⟨l, ⟨a', ea⟩, hmin⟩ =>
      have hq := lp_prime _ l ⟨a', ea⟩ hmin
      -- i + 2 = a' q
      have ha1 : 1 ≤ a' := by
        cases a' with
        | zero => rw [Nat.zero_mul] at ea; exact absurd ea (fun e => Nat.noConfusion e)
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hlt : a' < i + 2 := by
        rw [ea]
        have b : a' < a' * 2 := by rw [Nat.mul_two]; exact Nat.lt_add_of_pos_right ha1
        exact Nat.lt_of_lt_of_le b (Nat.mul_le_mul_left a' (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le l))))
      have eq' : i + 2 = (l + 1 + 1) * a' := by rw [ea, nmul_comm]
      have hpq : ¬ Dv (h + h + 1) (l + 1 + 1) := not_dv_of_mul _ _ _ (eq' ▸ ha)
      have hpa : ¬ Dv (h + h + 1) a' := not_dv_of_mul _ _ _ ((show i + 2 = a' * (l + 1 + 1) from ea) ▸ ha)
      have hpq' : ¬ Dv (h' + h' + 1) (l + 1 + 1) := not_dv_of_mul _ _ _ (eq' ▸ ha')
      have hpa' : ¬ Dv (h' + h' + 1) a' := not_dv_of_mul _ _ _ ((show i + 2 = a' * (l + 1 + 1) from ea) ▸ ha')
      have ih := leg_period F a' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hF)) ha1 h h' ((l + 1 + 1) * k) hp hp' hpa hpa'
        (by rw [e, ea]; lib_nat)
      have hqq : legB (h' + h' + 1) (l + 1 + 1) = legB (h + h + 1) (l + 1 + 1) := by
        cases l with
        | zero =>
          -- q = 2: h' = h + 4 a' k
          have e2 : h' = h + (a' * k) * 4 := QuadPeriod.double_inj _ _ (by
            have e3 : h' + h' + 1 = (h + (a' * k) * 4) + (h + (a' * k) * 4) + 1 := by rw [e, ea]; lib_nat
            exact Nat.succ.inj e3)
          rw [e2] at hp' ⊢
          exact two_period h (a' * k) (h_pos h hp) hp hp'
        | succ l' =>
          match odd_prime_form l' hq with
          | ⟨g, hg⟩ =>
            rw [hg]
            have hne : h ≠ g := fun hh => hpq (by rw [hg, hh]; exact dv_refl _)
            have hne' : h' ≠ g := fun hh => hpq' (by rw [hg, hh]; exact dv_refl _)
            rw [hg] at hq
            exact QuadPeriod.legB_mod_4q h h' g (a' * k) hp hp' ⟨⟨l' + 1, hg.symm⟩, hq⟩ hne hne' (by rw [e, ea, hg]; lib_nat)
      rw [eq', LegMul.legB_mul h' _ _ hp' hpq' hpa', LegMul.legB_mul h _ _ hp hpq hpa, hqq, ih]

end QuadAll

#print axioms QuadAll.bool_eq
#print axioms QuadAll.leg_one
#print axioms QuadAll.two_period
#print axioms QuadAll.odd_prime_form
#print axioms QuadAll.not_dv_of_mul
#print axioms QuadAll.leg_period
