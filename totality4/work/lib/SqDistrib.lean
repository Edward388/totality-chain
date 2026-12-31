/-
  lib/SqDistrib.lean — T46 shared library (G2117, for agent2 G289f-4h-8, second step of the 4-descent): a coprime
  product that is d times a square splits the factor d.

    sq_distrib   A·B = d·W², gcd(A, B) = 1, d > 0  ⇒  ∃ e f X Y, d = e·f, A = e·X², B = f·Y²
                 (e = gcd(A, d); no squarefreeness needed)
  Used after ConicParam.to_quartic: d₃W² = g₁(s, r)·g₂(s, r) with coprime values g₁, g₂ gives g₁ = e·X², g₂ = (d₃/e)·Y² —
  the 4-coverings D_e.  Lean 4 core only, proofs by hand (lib/Gcd bezout·gauss, LibCoprimeSq.coprime_sq), no axioms.
-/
import lib.CoprimeSqL

namespace LibSqDistrib
open LibGcd LibBurnside LibCoprimeSq

theorem pos_left {d e f : Nat} (hd : 0 < d) (h : d = e * f) : 0 < e := by
  cases e with
  | zero => rw [h, FTAChain.nzero_mul] at hd; exact absurd hd (Nat.lt_irrefl 0)
  | succ e => exact Nat.succ_pos e

theorem pos_right {d e f : Nat} (hd : 0 < d) (h : d = e * f) : 0 < f :=
  pos_left hd (show d = f * e by rw [h]; lib_nat)

/-- **Distributing d over a coprime factorization.** -/
theorem sq_distrib (A B d W : Nat) (hd : 0 < d) (hAB : ∀ c, c ∣ A → c ∣ B → c = 1) (h : A * B = d * (W * W)) :
    ∃ e f X Y, d = e * f ∧ A = e * (X * X) ∧ B = f * (Y * Y) := by
  obtain ⟨e, ⟨a1, hA⟩, ⟨f, hdf⟩, hmax, _⟩ := bezout A d
  have he : 0 < e := pos_left hd hdf
  have hf : 0 < f := pos_right hd hdf
  -- gcd(a1, f) = 1
  have hcf : ∀ c, c ∣ a1 → c ∣ f → c = 1 := fun c ⟨k, hk⟩ ⟨m, hm⟩ => by
    have h1 : e * c ∣ A := ⟨k, by rw [hA, hk]; lib_nat⟩
    have h2 : e * c ∣ d := ⟨m, by rw [hdf, hm]; lib_nat⟩
    obtain ⟨q, hq⟩ := hmax (e * c) h1 h2
    have e1 : 1 * e = (c * q) * e := by rw [show (c * q) * e = e * c * q by lib_nat, ← hq]; lib_nat
    exact dvd_one' ⟨q, nat_cancel he 1 (c * q) e1⟩
  -- a1·B = f·W²
  have eq1 : a1 * B = f * (W * W) := by
    have e2 : (a1 * B) * e = (f * (W * W)) * e := by
      rw [show (a1 * B) * e = (e * a1) * B by lib_nat, ← hA, h, hdf]; lib_nat
    exact nat_cancel he _ _ e2
  -- gcd(a1, B) = 1
  have ha1B : ∀ c, c ∣ a1 → c ∣ B → c = 1 := fun c hc1 hc2 =>
    hAB c (dvd_trans' hc1 ⟨e, by rw [hA]; lib_nat⟩) hc2
  -- gcd(a1, f·B) = 1
  have ha1fB : ∀ c, c ∣ a1 → c ∣ f * B → c = 1 := fun c hc1 hc2 => by
    have hcop : ∀ d', d' ∣ c → d' ∣ f → d' = 1 := fun d' hd1 hd2 => hcf d' (dvd_trans' hd1 hc1) hd2
    have hcB : c ∣ B := gauss hcop (by obtain ⟨k, hk⟩ := hc2; exact ⟨k, by rw [show B * f = f * B by lib_nat, hk]⟩)
    exact ha1B c hc1 hcB
  obtain ⟨X, hX⟩ := coprime_sq a1 (f * B) (f * W) ha1fB (by rw [show a1 * (f * B) = f * (a1 * B) by lib_nat, eq1]; lib_nat)
  -- f ∣ B
  have hfa1 : ∀ c, c ∣ f → c ∣ a1 → c = 1 := fun c h1 h2 => hcf c h2 h1
  obtain ⟨b1, hb1⟩ := gauss hfa1 (show f ∣ B * a1 from ⟨W * W, by rw [show B * a1 = a1 * B by lib_nat, eq1]⟩)
  have eq2 : b1 * a1 = W * W := by
    have e3 : (b1 * a1) * f = (W * W) * f := by
      rw [show (b1 * a1) * f = a1 * (f * b1) by lib_nat, ← hb1, eq1]; lib_nat
    exact nat_cancel hf _ _ e3
  have hb1a1 : ∀ c, c ∣ b1 → c ∣ a1 → c = 1 := fun c h1 h2 =>
    ha1B c h2 (dvd_trans' h1 ⟨f, by rw [hb1]; lib_nat⟩)
  obtain ⟨Y, hY⟩ := coprime_sq b1 a1 W hb1a1 eq2
  exact ⟨e, f, X, Y, hdf, by rw [hA, hX], by rw [hb1, hY]⟩

end LibSqDistrib

#print axioms LibSqDistrib.sq_distrib

#print axioms LibSqDistrib.pos_left
#print axioms LibSqDistrib.pos_right
