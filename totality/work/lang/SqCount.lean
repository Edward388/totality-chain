/-
  lang/SqCount — T48, cycle 598: **the number of square roots**: for p = 2m + 3 prime and every c ∈ 𝔽_p,
    #{x : x² = c} = 1 + χ(c)          (χ the Legendre symbol, QChar.chi)
  (c = 0: only 0; χ(c) = −1: none, by Euler's criterion; χ(c) = 1: c = s² (NthPow.nth_crit with n = 2) and the roots are s ≠ −s).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.NthPow
import lang.QChar
import lang.GaussSplit
import lang.ConicSum

namespace SqCount

open FTAChain ZMod YMChain FiniteRecChain QChar

variable (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)

abbrev K := ring (2 * m + 1 + 1)

include hpr in
theorem sq_eq (x s : Zp (2 * m + 1 + 1)) (h : (K m).mul x x = (K m).mul s s) : x = s ∨ x = (K m).neg s := by
  have e : (K m).mul ((K m).add x ((K m).neg s)) ((K m).add x s) = (K m).zero := by
    calc _ = (K m).add ((K m).mul x x) ((K m).neg ((K m).mul s s)) := by lib_ring
      _ = _ := by rw [h]; lib_ring
  cases nozd (2 * m + 1) hpr _ _ e with
  | inl h1 => left; calc x = (K m).add ((K m).add x ((K m).neg s)) s := by lib_ring
      _ = s := by rw [h1]; lib_ring
  | inr h1 => right; calc x = (K m).add ((K m).add x s) ((K m).neg s) := by lib_ring
      _ = _ := by rw [h1]; lib_ring

include hpr in
theorem ne_neg (s : Zp (2 * m + 1 + 1)) (hs : s ≠ (K m).zero) : s ≠ (K m).neg s := fun e => by
  have h2 : (K m).mul ((K m).add (K m).one (K m).one) s = (K m).zero := by
    calc _ = (K m).add s s := by lib_ring
      _ = (K m).add s ((K m).neg s) := by rw [← e]
      _ = _ := by lib_ring
  cases nozd (2 * m + 1) hpr _ _ h2 with
  | inl h1 => exact GaussSplit.two_ne_zero (2 * m) h1
  | inr h1 => exact hs h1

theorem zsum0 {A : Type} : ∀ l : List A, sumK LibInt.intR (fun _ => LibInt.intR.zero) l = 0
  | [] => rfl
  | _ :: l => by show LibInt.intR.add LibInt.intR.zero _ = 0; rw [zsum0 l]; rfl

include hpr in
/-- **#{x : x² = c} = 1 + χ(c).** -/
theorem sq_count (c : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR ((K m).mul x x) c) (ConicSum.L m) = 1 + chi m c := by
  have hc' : Complete LibInt.intR (ConicSum.L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR
  by_cases hc0 : c = (K m).zero
  · -- only x = 0
    have hpt : ∀ x, delta LibInt.intR ((K m).mul x x) c = delta LibInt.intR x (K m).zero := fun x => by
      unfold delta
      by_cases hx : x = (K m).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx, hc0]; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => by
          rw [hc0] at e
          cases nozd (2 * m + 1) hpr _ _ e with
          | inl h => exact hx h
          | inr h => exact hx h)]
    rw [sumK_ext _ _ _ hpt, hc' (K m).zero, hc0, chi_zero]; rfl
  · by_cases hq : Frobenius.pw (K m) c (m + 1) = (K m).one
    · obtain ⟨s, hs⟩ := (NthPow.nth_crit (2 * m + 1) hpr 2 (m + 1) (by lib_nat) c hc0).mpr hq
      have hs' : (K m).mul s s = c := by rw [← hs]; show _ = (K m).mul ((K m).mul (K m).one s) s; lib_ring
      have hs0 : s ≠ (K m).zero := fun e => hc0 (by rw [← hs', e]; lib_ring)
      have hpt : ∀ x, delta LibInt.intR ((K m).mul x x) c = LibInt.intR.add (delta LibInt.intR x s) (delta LibInt.intR x ((K m).neg s)) := fun x => by
        unfold delta
        by_cases h1 : x = s
        · rw [ite_pos' _ _ (by rw [h1, hs']), ite_pos' _ _ h1, ite_neg' _ _ (fun e => ne_neg m hpr s hs0 (h1.symm.trans e))]; rfl
        · by_cases h2 : x = (K m).neg s
          · rw [ite_pos' _ _ (by rw [h2, ← hs']; lib_ring), ite_neg' _ _ h1, ite_pos' _ _ h2]; rfl
          · rw [ite_neg' _ _ (fun e => by cases sq_eq m hpr x s (e.trans hs'.symm) with
              | inl h => exact h1 h
              | inr h => exact h2 h), ite_neg' _ _ h1, ite_neg' _ _ h2]; rfl
      rw [sumK_ext _ _ _ hpt, sumK_add, hc' s, hc' ((K m).neg s), chi_one_of m c hc0 hq]; rfl
    · have hpt : ∀ x, delta LibInt.intR ((K m).mul x x) c = LibInt.intR.zero := fun x => by
        unfold delta
        apply ite_neg'
        intro e
        apply hq
        exact (NthPow.nth_crit (2 * m + 1) hpr 2 (m + 1) (by lib_nat) c hc0).mp ⟨x, by rw [← e]; show (K m).mul ((K m).mul (K m).one x) x = _; lib_ring⟩
      rw [sumK_ext _ _ _ hpt, zsum0, chi_neg_of m c hc0 hq]; rfl

end SqCount

#print axioms SqCount.sq_eq
#print axioms SqCount.ne_neg
#print axioms SqCount.zsum0
#print axioms SqCount.sq_count
