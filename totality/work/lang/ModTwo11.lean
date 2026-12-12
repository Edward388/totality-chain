/-
  lang/ModTwo11 — T51 / G4 (b1) at all n, (sw2b′) minimum-2 case, tool: **reduction modulo 2 in O = ℤ[θ]**
  (N(x + yθ) = x² + xy + 3y²): every B ∈ O is r + 2λ with r ∈ {0, 1, θ, 1 − θ} (norms 0, 1, 3, 3), and
  N(r + 2λ) = N r + 2 K, so N B odd ⇒ r ∈ {1, θ, 1 − θ} and N r ∈ {1, 3}.
    red2       B = r + 2λ, r one of the four representatives
    en_shift   N(r + 2λ) = N r + 2 (2 r₁λ₁ + r₁λ₂ + λ₁r₂ + 6 r₂λ₂ + 2λ₁² + 2λ₁λ₂ + 6λ₂²)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.GaussInt
import lang.Euc11
import lib.IntRing

namespace ModTwo11

open Euc11 (en)

theorem red2 (B : Int × Int) : ∃ l r : Int × Int, B = (r.1 + 2 * l.1, r.2 + 2 * l.2) ∧
    (r = (0, 0) ∨ r = (1, 0) ∨ r = (0, 1) ∨ r = (1, -1)) := by
  obtain ⟨b1, b2⟩ := B
  rcases GaussInt.int_even_odd b1 with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
    rcases GaussInt.int_even_odd b2 with ⟨e2, h2⟩ | ⟨e2, h2⟩
  · refine ⟨(e1, e2), (0, 0), ?_, Or.inl rfl⟩
    rw [h1, h2]
    exact Prod.ext (show 2 * e1 = 0 + 2 * e1 by lib_int) (show 2 * e2 = 0 + 2 * e2 by lib_int)
  · refine ⟨(e1, e2), (0, 1), ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [h1, h2]
    exact Prod.ext (show 2 * e1 = 0 + 2 * e1 by lib_int) (show 2 * e2 + 1 = 1 + 2 * e2 by lib_int)
  · refine ⟨(e1, e2), (1, 0), ?_, Or.inr (Or.inl rfl)⟩
    rw [h1, h2]
    exact Prod.ext (show 2 * e1 + 1 = 1 + 2 * e1 by lib_int) (show 2 * e2 = 0 + 2 * e2 by lib_int)
  · refine ⟨(e1, e2 + 1), (1, -1), ?_, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [h1, h2]
    exact Prod.ext (show 2 * e1 + 1 = 1 + 2 * e1 by lib_int) (show 2 * e2 + 1 = -1 + 2 * (e2 + 1) by lib_int)

theorem en_shift (r l : Int × Int) :
    en (r.1 + 2 * l.1, r.2 + 2 * l.2) = en r + 2 * (2 * (r.1 * l.1) + r.1 * l.2 + l.1 * r.2 + 6 * (r.2 * l.2)
      + 2 * (l.1 * l.1) + 2 * (l.1 * l.2) + 6 * (l.2 * l.2)) := by
  show (r.1 + 2 * l.1) * (r.1 + 2 * l.1) + (r.1 + 2 * l.1) * (r.2 + 2 * l.2) + 3 * ((r.2 + 2 * l.2) * (r.2 + 2 * l.2))
    = r.1 * r.1 + r.1 * r.2 + 3 * (r.2 * r.2) + 2 * (2 * (r.1 * l.1) + r.1 * l.2 + l.1 * r.2 + 6 * (r.2 * l.2)
      + 2 * (l.1 * l.1) + 2 * (l.1 * l.2) + 6 * (l.2 * l.2))
  lib_int

end ModTwo11

#print axioms ModTwo11.red2
#print axioms ModTwo11.en_shift
