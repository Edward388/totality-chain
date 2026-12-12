/-
  bsd/MinE1.lean — T39 goal T39F-E2: a globally minimal Weierstrass model exists. E₁ : y² = x³ − x (a₄ = −1, the other
  coefficients 0, Δ = 64) satisfies Open.BSDF.Minimal: an integral change of variables with u = p^k, k ≥ 1, would give
  p ∣ 2s, p ∣ 3r − s², p ∣ 2t, p ∣ D = 3r² − 2st − 1, hence p ∣ 12 = 4(3r − s²)(3r + s²) + (2s)²s² − 12s(2t) − 12D.
  For p = 3: 3 ∣ 3r² − s(2t) − D = 1. For p = 2: 8 ∣ 2t and 16 ∣ D give 3r² − 1 ≡ 0 (mod 8), and no square is 3 mod 8.
    two_ne_one, two_or_three, minimal_e1, disc_e1, minimal_exists
  Lean 4 core plus stmt/bsdf/Curve, lib/Gcd, lib/IntRing, bsd/SqRes, bsd/Sel1Cop, bsd/TorsionImage.
-/
import stmt.bsdf.Curve
import lib.Gcd
import lib.IntRing
import bsd.SqRes
import bsd.Sel1Cop
import bsd.TorsionImage

namespace MinE1
open LibGcd LibInt SqRes Open.BSDF

/-- y² = x³ − x -/
def E1 : WCurve := ⟨0, 0, 0, -1, 0⟩

theorem two_ne_one (x : Int) : 2 * x ≠ 1 := fun h => by
  obtain ⟨X, hX⟩ := pm_exists x
  cases hX with
  | inl e =>
    subst e
    have e2 : 2 * X = 2 * 0 + 1 := Int.ofNat.inj h
    exact TorsionImage.odd_ne_even 0 X e2.symm
  | inr e =>
    subst e
    have e2 : Int.ofNat 1 = -Int.ofNat (2 * X) := by
      calc Int.ofNat 1 = 2 * -Int.ofNat X := h.symm
        _ = -(Int.ofNat 2 * Int.ofNat X) := by lib_int
    exact Nat.noConfusion (neg_zero e2).1

/-- a prime dividing 12 is 2 or 3 -/
theorem two_or_three {p : Nat} (hp : 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p) (h : p ∣ 12) : p = 2 ∨ p = 3 := by
  have h2 : ∀ q, q ∣ 2 → 2 ≤ q → q = 2 := fun q hq h2q =>
    Nat.le_antisymm (le_of_dvd' (Nat.zero_lt_succ 1) hq) h2q
  cases euclid_prime (a := 4) (b := 3) hp.2 h with
  | inl h4 =>
    cases euclid_prime (a := 2) (b := 2) hp.2 h4 with
    | inl e => exact Or.inl (h2 p e hp.1)
    | inr e => exact Or.inl (h2 p e hp.1)
  | inr h3 =>
    have le3 := le_of_dvd' (Nat.zero_lt_succ 2) h3
    cases Nat.lt_or_ge p 3 with
    | inl lt =>
      have e : p = 2 := Nat.le_antisymm (Nat.le_of_lt_succ lt) hp.1
      subst e
      obtain ⟨c, hc⟩ := h3
      exact absurd hc (TorsionImage.odd_ne_even 1 c)
    | inr ge => exact Or.inr (Nat.le_antisymm le3 ge)

/-- **E₁ : y² = x³ − x is a global minimal model.** -/
theorem minimal_e1 : Minimal E1 := by
  intro p k hp hk hL
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ k' =>
  obtain ⟨r, s, t, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩, ⟨c4, h4⟩, _⟩ := hL
  have h1' : 2 * s = (ipow (Int.ofNat p) k' * Int.ofNat p) * c1 :=
    (show 2 * s = (0 : Int) + 2 * s by lib_int).trans h1
  have h2' : 3 * r - s * s =
      (ipow (Int.ofNat p) k' * Int.ofNat p) * (ipow (Int.ofNat p) k' * Int.ofNat p) * c2 :=
    (show 3 * r - s * s = (0 : Int) - s * 0 + 3 * r - s * s by lib_int).trans h2
  have h3' : 2 * t = (ipow (Int.ofNat p) k' * Int.ofNat p) * (ipow (Int.ofNat p) k' * Int.ofNat p)
      * (ipow (Int.ofNat p) k' * Int.ofNat p) * c3 :=
    (show 2 * t = (0 : Int) + r * 0 + 2 * t by lib_int).trans h3
  have h4' : 3 * r * r - 2 * s * t - 1 = (ipow (Int.ofNat p) k' * Int.ofNat p) * (ipow (Int.ofNat p) k' * Int.ofNat p)
      * (ipow (Int.ofNat p) k' * Int.ofNat p) * (ipow (Int.ofNat p) k' * Int.ofNat p) * c4 :=
    (show 3 * r * r - 2 * s * t - 1 = (-1 : Int) - s * 0 + 2 * r * 0 - (t + r * s) * 0 + 3 * r * r - 2 * s * t by
      lib_int).trans h4
  generalize ipow (Int.ofNat p) k' = w at h1' h2' h3' h4'
  -- p ∣ 12
  have h12 : IDv (Int.ofNat p) 12 := by
    refine ⟨w * (4 * (w * Int.ofNat p) * c2 * (3 * r + s * s) + c1 * (w * Int.ofNat p) * c1 * (s * s)
      - 12 * s * ((w * Int.ofNat p) * (w * Int.ofNat p)) * c3
      - 12 * ((w * Int.ofNat p) * (w * Int.ofNat p) * (w * Int.ofNat p)) * c4), ?_⟩
    calc (12 : Int) = 4 * (3 * r - s * s) * (3 * r + s * s) + (2 * s) * (2 * s) * (s * s) - 12 * s * (2 * t)
          - 12 * (3 * r * r - 2 * s * t - 1) := by lib_int
      _ = 4 * ((w * Int.ofNat p) * (w * Int.ofNat p) * c2) * (3 * r + s * s)
          + ((w * Int.ofNat p) * c1) * ((w * Int.ofNat p) * c1) * (s * s)
          - 12 * s * ((w * Int.ofNat p) * (w * Int.ofNat p) * (w * Int.ofNat p) * c3)
          - 12 * ((w * Int.ofNat p) * (w * Int.ofNat p) * (w * Int.ofNat p) * (w * Int.ofNat p) * c4) := by
        rw [h4', h2', h3', h1']
      _ = _ := by lib_int
  cases two_or_three hp (idv_nat (m := p) (r := 12) h12) with
  | inr e3 =>
    subst e3
    have h3'' : 2 * t = (w * 3) * (w * 3) * (w * 3) * c3 := h3'
    have h4'' : 3 * r * r - 2 * s * t - 1 = (w * 3) * (w * 3) * (w * 3) * (w * 3) * c4 := h4'
    have h1d : IDv 3 1 := by
      refine ⟨r * r - s * ((w * 3) * (w * 3) * w * c3) - (w * 3) * (w * 3) * (w * 3) * w * c4, ?_⟩
      calc (1 : Int) = 3 * (r * r) - s * (2 * t) - (3 * r * r - 2 * s * t - 1) := by lib_int
        _ = 3 * (r * r) - s * ((w * 3) * (w * 3) * (w * 3) * c3)
            - (w * 3) * (w * 3) * (w * 3) * (w * 3) * c4 := by
          rw [h4'', h3'']
        _ = _ := by lib_int
    have e31 : (3 : Nat) = 1 := dvd_one' (idv_nat (m := 3) (r := 1) h1d)
    exact Nat.noConfusion (Nat.succ.inj (e31 : Nat.succ 2 = Nat.succ 0))
  | inl e2 =>
    subst e2
    have h3' : 2 * t = (w * 2) * (w * 2) * (w * 2) * c3 := h3'
    have h4' : 3 * r * r - 2 * s * t - 1 = (w * 2) * (w * 2) * (w * 2) * (w * 2) * c4 := h4'
    have ht : t = 4 * (w * w * w * c3) := Sel1Cop.cancel2 (by
      calc 2 * t = (w * 2) * (w * 2) * (w * 2) * c3 := h3'
        _ = 2 * (4 * (w * w * w * c3)) := by lib_int)
    have hD : 3 * (r * r) - 1 = 8 * (s * (w * w * w * c3) + 2 * (w * w * w * w * c4)) := by
      calc 3 * (r * r) - 1 = (3 * r * r - 2 * s * t - 1) + 2 * s * t := by lib_int
        _ = (w * 2) * (w * 2) * (w * 2) * (w * 2) * c4 + 2 * s * (4 * (w * w * w * c3)) := by rw [h4', ht]
        _ = _ := by lib_int
    generalize s * (w * w * w * c3) + 2 * (w * w * w * w * c4) = c at hD
    obtain ⟨R, hR⟩ := pm_exists r
    have hrr : r * r = Int.ofNat R * Int.ofNat R := pm_sq hR
    rw [hrr] at hD
    obtain ⟨q, hq⟩ := TorsionImage.parity R
    cases hq with
    | inl e =>
      subst e
      apply two_ne_one (6 * (Int.ofNat q * Int.ofNat q) - 4 * c)
      calc 2 * (6 * (Int.ofNat q * Int.ofNat q) - 4 * c)
          = 3 * (2 * Int.ofNat q * (2 * Int.ofNat q)) - 8 * c := by lib_int
        _ = 3 * (Int.ofNat (2 * q) * Int.ofNat (2 * q)) - 8 * c := rfl
        _ = (3 * (Int.ofNat (2 * q) * Int.ofNat (2 * q)) - 1) + 1 - 8 * c := by lib_int
        _ = 8 * c + 1 - 8 * c := by rw [hD]
        _ = 1 := by lib_int
    | inr e =>
      subst e
      obtain ⟨a, ha⟩ := TorsionImage.parity q
      cases ha with
      | inl e =>
        subst e
        apply two_ne_one (2 * (c - 6 * (Int.ofNat a * Int.ofNat a) - 3 * Int.ofNat a))
        apply Sel1Cop.cancel2
        calc 2 * (2 * (2 * (c - 6 * (Int.ofNat a * Int.ofNat a) - 3 * Int.ofNat a)))
            = 8 * c - (3 * ((2 * (2 * Int.ofNat a) + 1) * (2 * (2 * Int.ofNat a) + 1)) - 1) + 2 := by lib_int
          _ = 8 * c - (3 * (Int.ofNat (2 * (2 * a) + 1) * Int.ofNat (2 * (2 * a) + 1)) - 1) + 2 := rfl
          _ = 8 * c - 8 * c + 2 := by rw [hD]
          _ = 2 * 1 := by lib_int
      | inr e =>
        subst e
        apply two_ne_one (2 * (c - 6 * (Int.ofNat a * Int.ofNat a) - 9 * Int.ofNat a) - 6)
        apply Sel1Cop.cancel2
        calc 2 * (2 * (2 * (c - 6 * (Int.ofNat a * Int.ofNat a) - 9 * Int.ofNat a) - 6))
            = 8 * c - (3 * ((2 * (2 * Int.ofNat a + 1) + 1) * (2 * (2 * Int.ofNat a + 1) + 1)) - 1) + 2 := by lib_int
          _ = 8 * c - (3 * (Int.ofNat (2 * (2 * a + 1) + 1) * Int.ofNat (2 * (2 * a + 1) + 1)) - 1) + 2 := rfl
          _ = 8 * c - 8 * c + 2 := by rw [hD]
          _ = 2 * 1 := by lib_int

theorem disc_e1 : disc E1 = 64 := rfl

/-- **T39F-E2: there is a curve with Δ ≠ 0 that is a global minimal model.** -/
theorem minimal_exists : ∃ E : WCurve, disc E ≠ 0 ∧ Minimal E :=
  ⟨E1, fun h => Int.noConfusion (disc_e1.symm.trans h) (fun h' => Nat.noConfusion h'), minimal_e1⟩

end MinE1

#print axioms MinE1.two_ne_one
#print axioms MinE1.two_or_three
#print axioms MinE1.minimal_e1
#print axioms MinE1.disc_e1
#print axioms MinE1.minimal_exists
