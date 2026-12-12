/-
  lang/VecUnits — T51 / G4 (b1) at all n, (sw4) part (a), fibres: **if H₁(v) = N α + N β ≠ 0 and
  H₁(a v + b J v) = H₁(v), then (a, b) is one of the four units (±1, 0), (0, ±1) of Λ = O ⊕ O j** (VecNorm.norm_mul
  gives (N a + N b − 1) H₁(v) = 0, then lang/H1Vec.h1_vec).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.VecNorm
import lang.H1Vec
import lib.IntRing

namespace VecUnits

open Euc11 (en cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem units (a b α β : Int × Int) (hn0 : en α + en β ≠ 0)
    (h : en ((𝕆).add ((𝕆).mul a α) ((𝕆).mul b ((𝕆).neg (cj β)))) + en ((𝕆).add ((𝕆).mul a β) ((𝕆).mul b (cj α)))
      = en α + en β) :
    ((a = (1, 0) ∨ a = (-1, 0)) ∧ b = (0, 0)) ∨ (a = (0, 0) ∧ (b = (1, 0) ∨ b = (-1, 0))) := by
  have m := h.symm.trans (VecNorm.norm_mul a b α β)
  generalize hS : en a + en b = S at m
  generalize hN : en α + en β = N at m hn0
  have k : (S - 1) * N = 0 :=
    calc (S - 1) * N = S * N - N := by lib_int
      _ = N - N := by rw [← m]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ k with
  | inl h1 =>
    have s1 : en a + en b = 1 :=
      calc en a + en b = S := hS
        _ = (S - 1) + 1 := by lib_int
        _ = 0 + 1 := by rw [h1]; rfl
        _ = 1 := rfl
    exact H1Vec.h1_vec a b s1
  | inr h2 => exact absurd h2 hn0

end VecUnits

#print axioms VecUnits.units
