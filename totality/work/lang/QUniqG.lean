/-
  lang/QUniqG — T51 / G4 (b1) at all n, (sw4) uniqueness (i), ring part: **if x′ a′ + u′ y′ = 1, x g = x′ g′ (= w₁) and
  g u = g′ u′ (= w̄₂), then g′ = g (x a′ + u y′)**, so g | g′; by symmetry g′ | g, and g′ = ±g (units of O).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Ring11
import lib.RingTac
import lib.IntRing

namespace QUniqG

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem divides (x u g x' u' a' y' g' : Int × Int)
    (hb : (𝕆).add ((𝕆).mul x' a') ((𝕆).mul u' y') = (𝕆).one)
    (h1 : (𝕆).mul x g = (𝕆).mul x' g') (h2 : (𝕆).mul g u = (𝕆).mul g' u') :
    g' = (𝕆).mul g ((𝕆).add ((𝕆).mul x a') ((𝕆).mul u y')) :=
  calc g' = (𝕆).mul g' (𝕆).one := by lib_ring
    _ = (𝕆).mul g' ((𝕆).add ((𝕆).mul x' a') ((𝕆).mul u' y')) := by rw [hb]
    _ = (𝕆).add ((𝕆).mul a' ((𝕆).mul x' g')) ((𝕆).mul y' ((𝕆).mul g' u')) := by lib_ring
    _ = (𝕆).add ((𝕆).mul a' ((𝕆).mul x g)) ((𝕆).mul y' ((𝕆).mul g u)) := by rw [h1, h2]
    _ = (𝕆).mul g ((𝕆).add ((𝕆).mul x a') ((𝕆).mul u y')) := by lib_ring

end QUniqG

#print axioms QUniqG.divides
