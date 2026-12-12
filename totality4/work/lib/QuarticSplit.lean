/-
  lib/QuarticSplit.lean — T46 shared library (G2122, for agent2 G289f-4h-8, fourth step of the 4-descent): the
  non-coprime case of distributing d over G₁·G₂ = d·W².

    cop_sq_l      gcd(m, n) = 1 ⇒ gcd(m², n) = 1
    cop_sq        gcd(m, n) = 1 ⇒ gcd(m², n²) = 1
    split_gen     G₁ = g·A, G₂ = g·B, gcd(A, B) = 1, G₁G₂ = d·W², d, g > 0  ⇒
                  ∃ k e f X Y, d = k²·(e·f), G₁ = g·(e·X²), G₂ = g·(f·Y²)
  (with ResBound.res_dvd, g ∣ Res; so the 4-coverings are G₁ = (g e)·X² with g e ∣ Res·d.)
  Proof: h = gcd(g, W), g = h g₁, W = h W₁; g₁² ∣ d by Gauss; then SqDistrib.sq_distrib on A·B = (d/g₁²)·W₁².
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqDistrib

namespace LibQuarticSplit
open LibGcd LibBurnside LibCoprimeSq LibSqDistrib

theorem cop_sq_l {m n : Nat} (hc : ∀ c, c ∣ m → c ∣ n → c = 1) : ∀ c, c ∣ m * m → c ∣ n → c = 1 := fun c h1 h2 => by
  have hcm : ∀ d, d ∣ c → d ∣ m → d = 1 := fun d hd1 hd2 => hc d hd2 (dvd_trans' hd1 h2)
  exact hc c (gauss hcm h1) h2

theorem cop_sq {m n : Nat} (hc : ∀ c, c ∣ m → c ∣ n → c = 1) : ∀ c, c ∣ m * m → c ∣ n * n → c = 1 := by
  have h1 : ∀ c, c ∣ m * m → c ∣ n → c = 1 := cop_sq_l hc
  have h2 : ∀ c, c ∣ n → c ∣ m * m → c = 1 := fun c a b => h1 c b a
  have h3 : ∀ c, c ∣ n * n → c ∣ m * m → c = 1 := cop_sq_l h2
  exact fun c a b => h3 c b a

/-- **Distributing d when G₁, G₂ share the factor g.** -/
theorem split_gen (G1 G2 d W g A B : Nat) (hd : 0 < d) (hg : 0 < g) (h1 : G1 = g * A) (h2 : G2 = g * B)
    (hAB : ∀ c, c ∣ A → c ∣ B → c = 1) (h : G1 * G2 = d * (W * W)) :
    ∃ k e f X Y, d = k * k * (e * f) ∧ G1 = g * (e * (X * X)) ∧ G2 = g * (f * (Y * Y)) := by
  obtain ⟨hh, ⟨g1, hg1⟩, ⟨W1, hW1⟩, hmax, _⟩ := bezout g W
  have hhp : 0 < hh := pos_left hg hg1
  have hg1p : 0 < g1 := pos_right hg hg1
  -- gcd(g1, W1) = 1
  have hcop : ∀ c, c ∣ g1 → c ∣ W1 → c = 1 := fun c ⟨k, hk⟩ ⟨m, hm⟩ => by
    have e1 : hh * c ∣ g := ⟨k, by rw [hg1, hk]; lib_nat⟩
    have e2 : hh * c ∣ W := ⟨m, by rw [hW1, hm]; lib_nat⟩
    obtain ⟨q, hq⟩ := hmax (hh * c) e1 e2
    have e3 : 1 * hh = (c * q) * hh := by rw [show (c * q) * hh = hh * c * q by lib_nat, ← hq]; lib_nat
    exact dvd_one' ⟨q, nat_cancel hhp 1 (c * q) e3⟩
  -- g1²·(A·B) = d·W1²
  have hsq : (g1 * g1) * (A * B) = d * (W1 * W1) := by
    have e4 : ((g1 * g1) * (A * B)) * (hh * hh) = (d * (W1 * W1)) * (hh * hh) := by
      rw [show ((g1 * g1) * (A * B)) * (hh * hh) = (g * A) * (g * B) by rw [hg1]; lib_nat, ← h1, ← h2, h, hW1]; lib_nat
    exact nat_cancel (Nat.mul_pos hhp hhp) _ _ e4
  -- g1² ∣ d
  obtain ⟨d1, hd1⟩ := gauss (cop_sq hcop) (show g1 * g1 ∣ d * (W1 * W1) from ⟨A * B, hsq.symm⟩)
  have hd1p : 0 < d1 := pos_right hd (show d = (g1 * g1) * d1 by rw [hd1])
  have hAB' : A * B = d1 * (W1 * W1) := by
    have e5 : (A * B) * (g1 * g1) = (d1 * (W1 * W1)) * (g1 * g1) := by
      rw [show (A * B) * (g1 * g1) = (g1 * g1) * (A * B) by lib_nat, hsq, hd1]; lib_nat
    exact nat_cancel (Nat.mul_pos hg1p hg1p) _ _ e5
  obtain ⟨e, f, X, Y, he, hX, hY⟩ := sq_distrib A B d1 W1 hd1p hAB hAB'
  exact ⟨g1, e, f, X, Y, by rw [hd1, he], by rw [h1, hX], by rw [h2, hY]⟩

end LibQuarticSplit

#print axioms LibQuarticSplit.cop_sq_l
#print axioms LibQuarticSplit.cop_sq
#print axioms LibQuarticSplit.split_gen
