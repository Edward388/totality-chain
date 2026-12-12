/-
  lang/VecGcd — T51 / G4 (b1) at all n, (sw4) existence, gcd step: **for w = (w₁, w₂) ∈ O² with N w₁ + N w₂ ≠ 0 there
  are g, x, u, a, b in O with w₁ = g x, w̄₂ = g u, x a + u b = 1 and N g ≠ 0; then N w₁ + N w₂ = N g (N x + N u)**
  (g = gcd(w₁, w̄₂) from Euc11.egcd_exists, cancel g in the Bezout relation).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc11
import lib.RingTac
import lib.IntRing

namespace VecGcd

open Euc11 (en nrm cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem en_zero : en (𝕆).zero = 0 := show (0 : Int) * 0 + 0 * 0 + 3 * (0 * 0) = 0 by lib_int

theorem zero_of_en (z : Int × Int) (h : en z = 0) : z = (𝕆).zero :=
  Euc11.nrm_zero z (Int.ofNat.inj ((Euc11.nrm_cast z).trans h))

/-- **Cancellation in O.** -/
theorem cancel (g a b : Int × Int) (hg : en g ≠ 0) (h : (𝕆).mul g a = (𝕆).mul g b) : a = b := by
  have z : (𝕆).mul g ((𝕆).add a ((𝕆).neg b)) = (𝕆).zero :=
    calc (𝕆).mul g ((𝕆).add a ((𝕆).neg b))
        = (𝕆).add ((𝕆).mul g a) ((𝕆).neg ((𝕆).mul g b)) := by lib_ring
      _ = (𝕆).add ((𝕆).mul g b) ((𝕆).neg ((𝕆).mul g b)) := by rw [h]
      _ = (𝕆).zero := by lib_ring
  have n0 := congrArg en z
  rw [Euc11.en_mul, en_zero] at n0
  have n1 : en ((𝕆).add a ((𝕆).neg b)) = 0 := by
    cases LibInt.int_noZD _ _ n0 with
    | inl h => exact absurd h hg
    | inr h => exact h
  have w0 := zero_of_en _ n1
  calc a = (𝕆).add ((𝕆).add a ((𝕆).neg b)) b := by lib_ring
    _ = (𝕆).add (𝕆).zero b := by rw [w0]
    _ = b := by lib_ring

theorem en_mul_zero (x : Int × Int) : en ((𝕆).mul (𝕆).zero x) = 0 := by
  rw [Euc11.en_mul, en_zero]
  generalize en x = E
  lib_int

/-- **gcd split of a nonzero vector.** -/
theorem split (w1 w2 : Int × Int) (hn : en w1 + en w2 ≠ 0) :
    ∃ g x u a b : Int × Int, w1 = (𝕆).mul g x ∧ cj w2 = (𝕆).mul g u ∧
      (𝕆).add ((𝕆).mul x a) ((𝕆).mul u b) = (𝕆).one ∧ en g ≠ 0 :=
  match Euc11.egcd_exists (nrm (cj w2)) w1 (cj w2) (Nat.le_refl _) with
  | ⟨d, X, Y, hd, ⟨x, hx⟩, ⟨u, hu⟩⟩ => by
    have hd0 : en d ≠ 0 := fun h => by
      have d0 := zero_of_en d h
      have e1 : en w1 = 0 := by rw [hx, d0]; exact en_mul_zero x
      have e2 : en w2 = 0 := by
        rw [← Euc11.en_cj w2, hu, d0]; exact en_mul_zero u
      apply hn
      rw [e1, e2]
      lib_int
    have hb : (𝕆).add ((𝕆).mul x X) ((𝕆).mul u Y) = (𝕆).one := by
      apply cancel d _ _ hd0
      calc (𝕆).mul d ((𝕆).add ((𝕆).mul x X) ((𝕆).mul u Y))
          = (𝕆).add ((𝕆).mul X ((𝕆).mul d x)) ((𝕆).mul Y ((𝕆).mul d u)) := by lib_ring
        _ = (𝕆).add ((𝕆).mul X w1) ((𝕆).mul Y (cj w2)) := by rw [← hx, ← hu]
        _ = d := hd.symm
        _ = (𝕆).mul d (𝕆).one := by lib_ring
    exact ⟨d, x, u, X, Y, hx, hu, hb, hd0⟩

/-- **N w₁ + N w₂ = N g (N x + N u).** -/
theorem norm_split (w1 w2 g x u : Int × Int) (h1 : w1 = (𝕆).mul g x) (h2 : cj w2 = (𝕆).mul g u) :
    en w1 + en w2 = en g * (en x + en u) := by
  rw [← Euc11.en_cj w2, h1, h2, Euc11.en_mul, Euc11.en_mul]
  generalize en g = G
  generalize en x = A
  generalize en u = B
  lib_int

end VecGcd

#print axioms VecGcd.en_zero
#print axioms VecGcd.zero_of_en
#print axioms VecGcd.cancel
#print axioms VecGcd.en_mul_zero
#print axioms VecGcd.split
#print axioms VecGcd.norm_split
