/-
  lib/acc/AccFieldCost2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count, piece F2:
  the tower exponent recursion TD of AccFieldCost1 is bounded by (2n)^K when 1 ≤ n ≤ 2^K. An odd least prime factor p
  turns n into the even number (n/p)(p − 1), whose next step halves it, so every one or two steps multiply by at most
  2n and halve the argument.
    res2, lpk_even, odd_of_lpk, dv_mul      parity and division facts for the least prime factor
    TD_one, TD_le                           TD B 1 = 1;  1 ≤ n ≤ 2^K ⇒ TD B n ≤ (2n)^K
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost1

namespace LibAccFieldCost2
open LibAccFieldCost1 LibAccFactorD LibMod

theorem res2 (a : Nat) : md 2 a = 0 ∨ md 2 a = 1 := by
  have h := md_lt (n := 2) (by decide) a
  generalize md 2 a = r at h ⊢
  match r, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl
  | k + 2, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)

theorem lpk_even (m : Nat) (_h1 : 1 ≤ m) (h : md 2 m = 0) : lpk m = 0 := by
  cases hl : lpk m with
  | zero => rfl
  | succ d =>
    exfalso
    have hf := (find_all (fun k => Nat.beq (md (k + 2) m) 0) m).2.2 0
      (by show 0 < lpk m; rw [hl]; exact Nat.zero_lt_succ d)
    have e : Nat.beq (md 2 m) 0 = true := by rw [h]; rfl
    exact Bool.noConfusion (hf.symm.trans e)

theorem odd_of_lpk (n j : Nat) (hl : lpk n = j + 1) : md 2 n = 1 := by
  have hf := (find_all (fun k => Nat.beq (md (k + 2) n) 0) n).2.2 0
    (by show 0 < lpk n; rw [hl]; exact Nat.zero_lt_succ j)
  cases res2 n with
  | inl h0 =>
    have e : Nat.beq (md 2 n) 0 = true := by rw [h0]; rfl
    exact absurd (hf.symm.trans e) (fun h => Bool.noConfusion h)
  | inr h1 => exact h1

theorem dv_mul (p c : Nat) (hp : 0 < p) : dv p (p * c) = c := (md_unique hp (Nat.add_zero _).symm).2

theorem le2 (n : Nat) : n ≤ 2 * n := Nat.le_trans (Nat.le_add_left n n) (Nat.le_of_eq (Nat.two_mul n).symm)

theorem half_le (c X : Nat) (h : 2 * c ≤ 2 * X) : c ≤ X :=
  match Nat.lt_or_ge X c with
  | Or.inl hl =>
    have h1 : 2 * (X + 1) ≤ 2 * X := Nat.le_trans (Nat.mul_le_mul_left 2 hl) h
    absurd (Nat.le_trans (Nat.le_succ (2 * X + 1)) (Nat.le_of_eq (show 2 * X + 1 + 1 = 2 * (X + 1) by rfl) |> fun e => Nat.le_trans e h1)) (Nat.not_succ_le_self (2 * X))
  | Or.inr hg => hg

theorem TD_one : ∀ B, TD B 1 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem pow_pos1 (a : Nat) (ha : 1 ≤ a) : ∀ K, 1 ≤ a ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.le_trans (pow_pos1 a ha K) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ ha))

theorem pow_base' {a b : Nat} (h : a ≤ b) : ∀ K, a ^ K ≤ b ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.mul_le_mul (pow_base' h K) h

/-- the arithmetic closing step: x ≤ 2n, y ≤ n^K ⇒ x·y ≤ (2n)^(K+1). -/
theorem close (n K x y : Nat) (hx : x ≤ 2 * n) (hy : y ≤ n ^ K) : x * y ≤ (2 * n) ^ (K + 1) := by
  have h1 : n ^ K ≤ (2 * n) ^ K := pow_base' (le2 n) K
  show x * y ≤ (2 * n) ^ K * (2 * n)
  rw [Nat.mul_comm ((2 * n) ^ K)]
  exact Nat.mul_le_mul hx (Nat.le_trans hy h1)

/-- **The tower exponent bound.** -/
theorem TD_le : ∀ K B n, 1 ≤ n → n ≤ 2 ^ K → TD B n ≤ (2 * n) ^ K
  | 0, _, n, h1, hK => by
    have e : n = 1 := Nat.le_antisymm hK h1
    subst e; rw [TD_one]; exact Nat.le_refl 1
  | K + 1, 0, n, h1, _ => pow_pos1 _ (Nat.le_trans h1 (le2 n)) _
  | K + 1, B + 1, n, h1, hK => by
    have h2n : 1 ≤ 2 * n := Nat.le_trans h1 (le2 n)
    show (match Nat.decLe 2 n with
      | isFalse _ => 1
      | isTrue _ => (lpk n + 2) * TD B (dv (lpk n + 2) n * (lpk n + 1))) ≤ _
    cases Nat.decLe 2 n with
    | isFalse _ => exact pow_pos1 _ h2n _
    | isTrue h2 =>
      have hdvd := (lpk_dvd n h2).2
      have hodd : ∀ j, lpk n = j + 1 → md 2 n = 1 := fun j h => odd_of_lpk n j h
      generalize lpk n = L at hdvd hodd ⊢
      obtain ⟨c, hc⟩ := hdvd
      have hd : dv (L + 2) n = c := by rw [hc]; exact dv_mul _ c (Nat.zero_lt_succ _)
      rw [hd]
      have hc1 : 1 ≤ c := by
        cases c with
        | zero => rw [Nat.mul_zero] at hc; rw [hc] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
        | succ c => exact Nat.le_add_left 1 c
      have hpn : L + 2 ≤ n := by
        rw [hc]; exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hc1)
      cases hl : L with
      | zero =>
        rw [hl] at hc
        have hcK : c ≤ 2 ^ K := by
          have : 2 * c ≤ 2 * 2 ^ K := by rw [← hc, Nat.mul_comm 2 (2 ^ K)]; exact hK
          exact half_le _ _ this
        have ih := TD_le K B c hc1 hcK
        have hcn : 2 * c = n := hc.symm
        show 2 * TD B (c * 1) ≤ _
        rw [Nat.mul_one]
        refine close n K 2 _ (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm) (Nat.mul_le_mul_left 2 h1)) ?_
        rw [← hcn]
        refine Nat.le_trans ih (Nat.le_of_eq ?_)
        rfl
      | succ j =>
        rw [hl] at hc hpn
        have hn1 : md 2 n = 1 := hodd j hl
        have hp3 : md 2 (j + 1 + 2) = 1 := by
          have e := md_mul (n := 2) (by decide) (j + 1 + 2) c
          rw [← hc, hn1] at e
          cases res2 (j + 1 + 2) with
          | inr h => exact h
          | inl h => rw [h, Nat.zero_mul] at e; exact absurd e (by decide)
        have hp2 : md 2 (j + 1 + 1) = 0 := by
          have e := md_add (n := 2) (by decide) (j + 1 + 1) 1
          cases res2 (j + 1 + 1) with
          | inl h => exact h
          | inr h =>
            rw [h] at e
            have e2 : md 2 (j + 1 + 2) = 0 := e
            rw [hp3] at e2; exact absurd e2 (by decide)
        have hm0 : md 2 (c * (j + 1 + 1)) = 0 := by
          rw [md_mul (n := 2) (by decide), hp2, Nat.mul_zero]; rfl
        have hm2 : 2 ≤ c * (j + 1 + 1) :=
          Nat.le_trans (Nat.le_add_left 2 j) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hc1))
        have hmn : c * (j + 1 + 1) ≤ n := by
          rw [hc, Nat.mul_comm]; exact Nat.mul_le_mul_right c (Nat.le_succ _)
        generalize hmdef : c * (j + 1 + 1) = m at hm0 hm2 hmn
        cases B with
        | zero =>
          show (j + 1 + 2) * 1 ≤ _
          exact close n K _ 1 (Nat.le_trans hpn (le2 n)) (pow_pos1 n h1 K)
        | succ B =>
          show (j + 1 + 2) * (match Nat.decLe 2 m with
            | isFalse _ => 1
            | isTrue _ => (lpk m + 2) * TD B (dv (lpk m + 2) m * (lpk m + 1))) ≤ _
          cases Nat.decLe 2 m with
          | isFalse h => exact absurd hm2 h
          | isTrue _ =>
            have hlm : lpk m = 0 := lpk_even m (Nat.le_trans (by decide) hm2) hm0
            rw [hlm]
            have hs := spec 2 m
            rw [hm0, Nat.add_zero] at hs
            generalize hh : dv 2 m = h at hs
            show (j + 1 + 2) * (2 * TD B (h * 1)) ≤ _
            rw [Nat.mul_one]
            have hh1 : 1 ≤ h := by
              cases h with
              | zero => rw [Nat.mul_zero] at hs; rw [hs] at hm2; exact absurd hm2 (by decide)
              | succ h => exact Nat.le_add_left 1 h
            have hhK : h ≤ 2 ^ K := by
              have : 2 * h ≤ 2 * 2 ^ K := by
                rw [← hs, Nat.mul_comm 2 (2 ^ K)]; exact Nat.le_trans hmn hK
              exact half_le _ _ this
            have ih := TD_le K B h hh1 hhK
            rw [show (j + 1 + 2) * (2 * TD B h) = ((j + 1 + 2) * 2) * TD B h by generalize TD B h = t; lib_nat]
            refine close n K _ _ ?_ (Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (congrArg (· ^ K) hs.symm)) (pow_base' hmn K)))
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 2 hpn

end LibAccFieldCost2

#print axioms LibAccFieldCost2.res2
#print axioms LibAccFieldCost2.lpk_even
#print axioms LibAccFieldCost2.odd_of_lpk
#print axioms LibAccFieldCost2.dv_mul
#print axioms LibAccFieldCost2.le2
#print axioms LibAccFieldCost2.half_le
#print axioms LibAccFieldCost2.TD_one
#print axioms LibAccFieldCost2.pow_pos1
#print axioms LibAccFieldCost2.pow_base'
#print axioms LibAccFieldCost2.close
#print axioms LibAccFieldCost2.TD_le
