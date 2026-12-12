/-
  lang/VeluOrb — G4 (b2), E2-a1: **Vélu's X is the sum of x over the T-orbit** on 11a3 : y² + y = x³ − x², T = (0, 0).
  With u x = 1 and v (x − 1) = 1 (x ∉ {0, 1}) the five points P + kT have x-coordinates
    x,  x(P + T) = −y u²,  x(P − T) = (y + 1) u²,  x(P + 2T) = ((y + 1) v)² − x,  x(P − 2T) = (y v)² − x,
  and their sum minus 2 is x + u² + 2v + v² = X(P) (lang/Velu5). So X is constant on τ-orbits once τ⁵ = id (G4Map).
    orbit_sum   the identity, in every commutative ring
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace VeluOrb

variable {R : Type} (K : DetChain.CRing R)

/-- the five x-coordinates of an orbit, summed, minus 2. -/
def oSum (x y u v : R) : R :=
  LibRing.sub K
    (K.add (K.add (K.add (K.add x (K.neg (K.mul y (K.mul u u)))) (K.mul (K.add y K.one) (K.mul u u)))
      (LibRing.sub K (K.mul (K.mul (K.add y K.one) v) (K.mul (K.add y K.one) v)) x))
      (LibRing.sub K (K.mul (K.mul y v) (K.mul y v)) x))
    (LibRing.castZ K 2)

/-- Vélu's X with inverse atoms. -/
def vX (x u v : R) : R := K.add (K.add (K.add x (K.mul u u)) (K.mul (LibRing.castZ K 2) v)) (K.mul v v)

/-- **the orbit sum is Vélu's X.** -/
theorem orbit_sum (x y u v : R)
    (hE : K.add (K.mul y y) y = LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))
    (hv : K.mul v (LibRing.sub K x K.one) = K.one) :
    oSum K x y u v = vX K x u v := by
  calc oSum K x y u v = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.mul (K.mul v v) (K.add (K.mul (LibRing.castZ K 2) (K.add (K.mul y y) y)) K.one))) (K.neg (LibRing.castZ K 2)) := by unfold oSum; lib_ring
    _ = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.mul (K.mul v v) (K.add (K.mul (LibRing.castZ K 2) (LibRing.sub K (LibRing.pw K x 3) (LibRing.pw K x 2))) K.one))) (K.neg (LibRing.castZ K 2)) := by rw [hE]
    _ = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.add (K.mul v v) (K.mul (K.mul (LibRing.castZ K 2) (K.mul x x)) (K.mul (K.mul v (LibRing.sub K x K.one)) v)))) (K.neg (LibRing.castZ K 2)) := by lib_ring
    _ = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.add (K.mul v v) (K.mul (K.mul (LibRing.castZ K 2) (K.mul x x)) (K.mul K.one v)))) (K.neg (LibRing.castZ K 2)) := by rw [hv]
    _ = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.add (K.add (K.mul v v) (K.mul (K.mul (LibRing.castZ K 2) (K.add x K.one)) (K.mul v (LibRing.sub K x K.one)))) (K.mul (LibRing.castZ K 2) v))) (K.neg (LibRing.castZ K 2)) := by lib_ring
    _ = K.add (K.add (K.add (K.neg x) (K.mul u u)) (K.add (K.add (K.mul v v) (K.mul (K.mul (LibRing.castZ K 2) (K.add x K.one)) K.one)) (K.mul (LibRing.castZ K 2) v))) (K.neg (LibRing.castZ K 2)) := by rw [hv]
    _ = vX K x u v := by unfold vX; lib_ring

end VeluOrb

#print axioms VeluOrb.oSum
#print axioms VeluOrb.vX
#print axioms VeluOrb.orbit_sum
