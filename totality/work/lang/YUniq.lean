/-
  lang/YUniq — T51 / G4 (b1) at all n, (sw4) uniqueness of the second coordinate: **in the j-stable HNF lattice
  (g, c, m) with N g ≠ 0 and m ≠ 0, the coordinates (x, y), (x, y′) of the same vector agree: y = y′**
  (cancel the common term x h, then cancel k = m ḡ, N k = m² N g ≠ 0; lang/VecGcd.cancel).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.VecGcd
import lib.RingTac
import lib.IntRing

namespace YUniq

open Euc11 (en cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem en_k (g : Int × Int) (m : Int) (hg : en g ≠ 0) (hm : m ≠ 0) : en ((𝕆).mul (m, 0) (cj g)) ≠ 0 := by
  rw [Euc11.en_mul, Euc11.en_cj]
  have e : en ((m, 0) : Int × Int) = m * m := show m * m + m * 0 + 3 * (0 * 0) = m * m by lib_int
  rw [e]
  intro h
  cases LibInt.int_noZD _ _ h with
  | inl h1 =>
    cases LibInt.int_noZD _ _ h1 with
    | inl h2 => exact hm h2
    | inr h2 => exact hm h2
  | inr h1 => exact hg h1

theorem y_uniq (g c x y y' : Int × Int) (m : Int) (hg : en g ≠ 0) (hm : m ≠ 0)
    (e : (𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g)))) ((𝕆).mul y ((𝕆).mul (m, 0) (cj g)))
      = (𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g)))) ((𝕆).mul y' ((𝕆).mul (m, 0) (cj g)))) :
    y = y' := by
  apply VecGcd.cancel ((𝕆).mul (m, 0) (cj g)) y y' (en_k g m hg hm)
  calc (𝕆).mul ((𝕆).mul (m, 0) (cj g)) y
      = (𝕆).add ((𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g)))) ((𝕆).mul y ((𝕆).mul (m, 0) (cj g))))
          ((𝕆).neg ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g))))) := by lib_ring
    _ = (𝕆).add ((𝕆).add ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g)))) ((𝕆).mul y' ((𝕆).mul (m, 0) (cj g))))
          ((𝕆).neg ((𝕆).mul x ((𝕆).neg ((𝕆).mul (cj c) (cj g))))) := by rw [e]
    _ = (𝕆).mul ((𝕆).mul (m, 0) (cj g)) y' := by lib_ring

end YUniq

#print axioms YUniq.en_k
#print axioms YUniq.y_uniq
