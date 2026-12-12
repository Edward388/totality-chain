/-
  ns/LerayProj2.lean — T37 cycle 874 (goal G583): more on the one-mode Leray projection P v = v − (k·v)κk, over any
  commutative ring (κ given with κ·(k·k) = 1 only where needed):
    selfadj      (P v)·w = v·(P w)
    fix          k·a = 0  ⇒  P a = a
    proj_test    k·a = 0  ⇒  a·(P F) = a·F
  So projecting the explicit forcing of the semi-implicit 3D Galerkin step keeps the energy neutrality
  Σ_p a_p·(P F)_p = Σ_p a_p·F_p = B(a, a, a) = 0 (FourierGalerkin.neutral) for divergence-free states.

  Lean 4 core plus ns/LerayProj (proj, smul3), lib/RingTac.
-/
import ns.LerayProj

namespace LerayProj2
open DetChain NSChain LibRing FourierGalerkin LerayProj

section Gen
variable {R : Type} (K : CRing R)

theorem selfadj (κ : R) (k v w : V3 R) : dot3 K (proj K κ k v) w = dot3 K v (proj K κ k w) := by
  cases k with
  | mk kx ky kz => cases v with
    | mk vx vy vz => cases w with
      | mk wx wy wz =>
        show K.add (K.add (K.mul (K.add vx (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx vx) (K.mul ky vy)) (K.mul kz vz)) κ) kx))) wx)
            (K.mul (K.add vy (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx vx) (K.mul ky vy)) (K.mul kz vz)) κ) ky))) wy))
            (K.mul (K.add vz (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx vx) (K.mul ky vy)) (K.mul kz vz)) κ) kz))) wz)
          = K.add (K.add (K.mul vx (K.add wx (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx wx) (K.mul ky wy)) (K.mul kz wz)) κ) kx))))
            (K.mul vy (K.add wy (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx wx) (K.mul ky wy)) (K.mul kz wz)) κ) ky)))))
            (K.mul vz (K.add wz (K.neg (K.mul (K.mul (K.add (K.add (K.mul kx wx) (K.mul ky wy)) (K.mul kz wz)) κ) kz))))
        lib_ring

theorem fix (κ : R) (k a : V3 R) (ha : dot3 K k a = K.zero) : proj K κ k a = a := by
  unfold proj
  rw [ha]
  cases a with
  | mk ax ay az =>
    show (⟨K.add ax (K.neg (K.mul (K.mul K.zero κ) k.x)), K.add ay (K.neg (K.mul (K.mul K.zero κ) k.y)),
      K.add az (K.neg (K.mul (K.mul K.zero κ) k.z))⟩ : V3 R) = ⟨ax, ay, az⟩
    have ex : K.add ax (K.neg (K.mul (K.mul K.zero κ) k.x)) = ax := by lib_ring
    have ey : K.add ay (K.neg (K.mul (K.mul K.zero κ) k.y)) = ay := by lib_ring
    have ez : K.add az (K.neg (K.mul (K.mul K.zero κ) k.z)) = az := by lib_ring
    rw [ex, ey, ez]

theorem proj_test (κ : R) (k a F : V3 R) (ha : dot3 K k a = K.zero) : dot3 K a (proj K κ k F) = dot3 K a F := by
  rw [← selfadj K κ k a F, fix K κ k a ha]

end Gen

end LerayProj2

#print axioms LerayProj2.selfadj
#print axioms LerayProj2.fix
#print axioms LerayProj2.proj_test
