/-
  ns/LerayProj.lean — T37 cycle 871 (goal G580): the discrete Leray projection on one Fourier mode, over an ordered
  field (ℚ included): for a wave vector k with k·k ≠ 0 and κ = (k·k)⁻¹,
    P v = v − (k·v)κ k
  satisfies  k·(P v) = 0 (divergence-free),  P(P v) = P v,  and  |P v|² + (k·v)²κ = |v|²  (so |P v|² ≤ |v|²).
  This is the projection the semi-implicit 3D Galerkin scheme needs to keep the state divergence-free, so that
  FourierGalerkin.neutral applies at every step (G574b).

  Lean 4 core plus ns/FourierGalerkin (V3, dot3), lib/RingTac.
-/
import ns.FourierGalerkin
import lib.RingTac

namespace LerayProj
open DetChain NSChain LibRing FourierGalerkin

section Gen
variable {R : Type} (K : CRing R)

def smul3 (c : R) (v : V3 R) : V3 R := ⟨K.mul c v.x, K.mul c v.y, K.mul c v.z⟩

def proj (κ : R) (k v : V3 R) : V3 R := add3 K v (neg3 K (smul3 K (K.mul (dot3 K k v) κ) k))

theorem div_free (κ : R) (k v : V3 R) (hκ : K.mul (dot3 K k k) κ = K.one) : dot3 K k (proj K κ k v) = K.zero := by
  unfold proj add3 neg3 smul3 dot3
  unfold dot3 at hκ
  generalize hd : K.add (K.add (K.mul k.x v.x) (K.mul k.y v.y)) (K.mul k.z v.z) = d
  have t : K.add (K.add (K.mul k.x (K.add v.x (K.neg (K.mul (K.mul d κ) k.x))))
      (K.mul k.y (K.add v.y (K.neg (K.mul (K.mul d κ) k.y))))) (K.mul k.z (K.add v.z (K.neg (K.mul (K.mul d κ) k.z))))
      = K.add (K.add (K.add (K.mul k.x v.x) (K.mul k.y v.y)) (K.mul k.z v.z))
        (K.neg (K.mul d (K.mul (K.add (K.add (K.mul k.x k.x) (K.mul k.y k.y)) (K.mul k.z k.z)) κ))) := by lib_ring
  rw [t, hκ, hd]; lib_ring

theorem energy (κ : R) (k v : V3 R) (hκ : K.mul (dot3 K k k) κ = K.one) :
    K.add (dot3 K (proj K κ k v) (proj K κ k v)) (K.mul (K.mul (dot3 K k v) (dot3 K k v)) κ) = dot3 K v v := by
  unfold proj add3 neg3 smul3 dot3
  unfold dot3 at hκ
  generalize hd : K.add (K.add (K.mul k.x v.x) (K.mul k.y v.y)) (K.mul k.z v.z) = d
  generalize hk : K.add (K.add (K.mul k.x k.x) (K.mul k.y k.y)) (K.mul k.z k.z) = kk at hκ
  -- expand: |v|² − 2dκ(k·v) + d²κ²|k|² + d²κ = |v|² − 2d²κ + d²κ(κ kk) + d²κ = |v|²
  have t : K.add (K.add (K.add (K.mul (K.add v.x (K.neg (K.mul (K.mul d κ) k.x))) (K.add v.x (K.neg (K.mul (K.mul d κ) k.x))))
      (K.mul (K.add v.y (K.neg (K.mul (K.mul d κ) k.y))) (K.add v.y (K.neg (K.mul (K.mul d κ) k.y)))))
      (K.mul (K.add v.z (K.neg (K.mul (K.mul d κ) k.z))) (K.add v.z (K.neg (K.mul (K.mul d κ) k.z)))))
      (K.mul (K.mul d d) κ)
      = K.add (K.add (K.add (K.mul v.x v.x) (K.mul v.y v.y)) (K.mul v.z v.z))
        (K.add (K.mul (K.mul (K.mul d d) κ) (K.add (K.mul kk κ) (K.neg K.one)))
          (K.mul (K.add (K.mul d K.one) (K.neg (K.add (K.add (K.mul k.x v.x) (K.mul k.y v.y)) (K.mul k.z v.z))))
            (K.mul (K.add d d) κ))) := by
    rw [← hk]; lib_ring
  rw [t, hκ, hd]; lib_ring

theorem idem (κ : R) (k v : V3 R) (hκ : K.mul (dot3 K k k) κ = K.one) : proj K κ k (proj K κ k v) = proj K κ k v := by
  have h0 := div_free K κ k v hκ
  show add3 K (proj K κ k v) (neg3 K (smul3 K (K.mul (dot3 K k (proj K κ k v)) κ) k)) = proj K κ k v
  rw [h0]
  generalize proj K κ k v = w
  cases w with
  | mk wx wy wz =>
    show (⟨K.add wx (K.neg (K.mul (K.mul K.zero κ) k.x)), K.add wy (K.neg (K.mul (K.mul K.zero κ) k.y)),
      K.add wz (K.neg (K.mul (K.mul K.zero κ) k.z))⟩ : V3 R) = ⟨wx, wy, wz⟩
    have ex : K.add wx (K.neg (K.mul (K.mul K.zero κ) k.x)) = wx := by lib_ring
    have ey : K.add wy (K.neg (K.mul (K.mul K.zero κ) k.y)) = wy := by lib_ring
    have ez : K.add wz (K.neg (K.mul (K.mul K.zero κ) k.z)) = wz := by lib_ring
    rw [ex, ey, ez]

end Gen

end LerayProj

#print axioms LerayProj.div_free
#print axioms LerayProj.energy
#print axioms LerayProj.idem
