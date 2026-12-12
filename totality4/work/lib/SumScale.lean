/-
  lib/SumScale.lean — T46 shared library (G1515a, counting tools for Jacobi's two-square formula): Nat sums over ranges.

    S1 g A        Σ_{a < A} g(a)  (Nat)
    S1_ext        pointwise equal on a < A ⇒ equal sums
    S1_zero_tail  g(a) = 0 for A ≤ a < A + B ⇒ S1 g (A + B) = S1 g A
    S1_scale      g(a) = 0 whenever p ∤ a (0 < p) ⇒ Σ_{a < pA} g(a) = Σ_{a' < A} g(p·a')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqCount

namespace LibSumScale
open LibMod

def S1 (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | A + 1 => S1 g A + g A

theorem S1_ext (g h : Nat → Nat) : ∀ A, (∀ a, a < A → g a = h a) → S1 g A = S1 h A
  | 0, _ => rfl
  | A + 1, hgh => by
    show S1 g A + g A = S1 h A + h A
    rw [S1_ext g h A (fun a ha => hgh a (Nat.lt_succ_of_lt ha)), hgh A (Nat.lt_succ_self A)]

theorem S1_zero_tail (g : Nat → Nat) (A : Nat) : ∀ B, (∀ j, j < B → g (A + j) = 0) → S1 g (A + B) = S1 g A
  | 0, _ => rfl
  | B + 1, h => by
    show S1 g (A + B) + g (A + B) = S1 g A
    rw [S1_zero_tail g A B (fun j hj => h j (Nat.lt_succ_of_lt hj)), h B (Nat.lt_succ_self B)]
    rfl

theorem not_dvd_mid {p A j : Nat} (hj0 : 0 < j) (hjp : j < p) : ¬ p ∣ p * A + j := by
  intro h
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le j) hjp
  have h1 := md_zero_of_dvd hp h
  have h2 := md_unique (n := p) (a := p * A + j) (q := A) (r := j) hjp rfl
  rw [h2.1] at h1
  exact Nat.lt_irrefl 0 (h1 ▸ hj0)

theorem S1_scale {p : Nat} (hp : 0 < p) (g : Nat → Nat) (hg : ∀ a, ¬ p ∣ a → g a = 0) :
    ∀ A, S1 g (p * A) = S1 (fun a' => g (p * a')) A
  | 0 => by show S1 g 0 = 0; rfl
  | A + 1 => by
    obtain ⟨q, hq⟩ := LibHeckeRel.ex_add (Nat.succ_le_of_lt hp)
    have e : p * (A + 1) = (p * A + 1) + q := by rw [Nat.mul_succ, hq]; lib_nat
    rw [e, S1_zero_tail g (p * A + 1) q (fun j hj => hg _ (by
      rw [show p * A + 1 + j = p * A + (j + 1) by lib_nat]
      exact not_dvd_mid (Nat.zero_lt_succ j) (by rw [hq]; exact Nat.succ_lt_succ hj)))]
    show S1 g (p * A) + g (p * A) = S1 (fun a' => g (p * a')) A + g (p * A)
    rw [S1_scale hp g hg A]

end LibSumScale

#print axioms LibSumScale.S1_ext
#print axioms LibSumScale.S1_zero_tail
#print axioms LibSumScale.not_dvd_mid
#print axioms LibSumScale.S1_scale
