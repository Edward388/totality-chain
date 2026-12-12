/-
  lang/QUniqC — T51 / G4 (b1) at all n, (sw4) uniqueness (ii), ring part: **if x a + u y = 1, x z = M q₁ and u z = M q₂
  in O, then z = M (a q₁ + y q₂)** (z = z (x a + u y) = a (x z) + y (u z)); with M = m, z = c̄ − c̄′ and the Bezout
  relation of lang/QBezout this gives c ≡ c′ (mod m).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Ring11
import lib.RingTac
import lib.IntRing

namespace QUniqC

local notation "𝕆" => Ring11.ring11 LibInt.intR

theorem cancel_m (x u a y z q1 q2 M : Int × Int)
    (hb : (𝕆).add ((𝕆).mul x a) ((𝕆).mul u y) = (𝕆).one)
    (h1 : (𝕆).mul x z = (𝕆).mul M q1) (h2 : (𝕆).mul u z = (𝕆).mul M q2) :
    z = (𝕆).mul M ((𝕆).add ((𝕆).mul a q1) ((𝕆).mul y q2)) :=
  calc z = (𝕆).mul z (𝕆).one := by lib_ring
    _ = (𝕆).mul z ((𝕆).add ((𝕆).mul x a) ((𝕆).mul u y)) := by rw [hb]
    _ = (𝕆).add ((𝕆).mul a ((𝕆).mul x z)) ((𝕆).mul y ((𝕆).mul u z)) := by lib_ring
    _ = (𝕆).add ((𝕆).mul a ((𝕆).mul M q1)) ((𝕆).mul y ((𝕆).mul M q2)) := by rw [h1, h2]
    _ = (𝕆).mul M ((𝕆).add ((𝕆).mul a q1) ((𝕆).mul y q2)) := by lib_ring

end QUniqC

#print axioms QUniqC.cancel_m
