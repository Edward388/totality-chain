/-
  lang/SplitPhi11 — T51 / G4 (b2), (E1b uniform) the split-prime bridge: **O/p ≅ 𝔽_p × 𝔽_p** when θ² − θ + 3 has a
  root r (p split in ℚ(√−11)).  In any commutative ring with r² − r + 3 = 0 put
    φ(x₁, x₂) = (x₁ + x₂ r, x₁ + x₂ (1 − r))       (the two embeddings θ ↦ r, θ ↦ r̄ = 1 − r)
  Then
    phi_mul    φ(x y) = φ(x) φ(y) coordinatewise           (O-multiplication: (x₁ + x₂θ)(y₁ + y₂θ), θ² = θ − 3)
    phi_norm   N x = x₁² + x₁x₂ + 3x₂² = φ₁(x) φ₂(x)
    phi_inv    with d = 1 − 2r and d e = 1: x₂ = e(φ₁ − φ₂)·(−1), x₁ = φ₁ − x₂ r — φ is invertible
    disc       d² = −11  (so d is a unit when 11 is)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace SplitPhi11

open LibRing (castZ)

variable {R : Type} (K : DetChain.CRing R)

/-- O-multiplication in coordinates (θ² = θ − 3). -/
def mO (x y : R × R) : R × R :=
  (K.add (K.mul x.1 y.1) (K.neg (K.mul (castZ K 3) (K.mul x.2 y.2))),
   K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul x.2 y.2))

def nO (x : R × R) : R := K.add (K.add (K.mul x.1 x.1) (K.mul x.1 x.2)) (K.mul (castZ K 3) (K.mul x.2 x.2))

/-- the two embeddings. -/
def phi1 (r : R) (x : R × R) : R := K.add x.1 (K.mul x.2 r)
def phi2 (r : R) (x : R × R) : R := K.add x.1 (K.mul x.2 (K.add K.one (K.neg r)))

theorem disc (r : R) (hr : K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3) = K.zero) :
    K.mul (K.add K.one (K.mul (castZ K (-2)) r)) (K.add K.one (K.mul (castZ K (-2)) r)) = castZ K (-11) := by
  calc _ = K.add (K.mul (castZ K 4) (K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3))) (castZ K (-11)) := by lib_ring
    _ = castZ K (-11) := by rw [hr]; lib_ring

theorem phi1_mul (r : R) (hr : K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3) = K.zero) (x y : R × R) :
    phi1 K r (mO K x y) = K.mul (phi1 K r x) (phi1 K r y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show K.add (K.add (K.mul x1 y1) (K.neg (K.mul (castZ K 3) (K.mul x2 y2))))
      (K.mul (K.add (K.add (K.mul x1 y2) (K.mul x2 y1)) (K.mul x2 y2)) r)
    = K.mul (K.add x1 (K.mul x2 r)) (K.add y1 (K.mul y2 r))
  calc _ = K.add (K.mul (K.add x1 (K.mul x2 r)) (K.add y1 (K.mul y2 r)))
          (K.neg (K.mul (K.mul x2 y2) (K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3)))) := by lib_ring
    _ = _ := by rw [hr]; lib_ring

theorem phi2_mul (r : R) (hr : K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3) = K.zero) (x y : R × R) :
    phi2 K r (mO K x y) = K.mul (phi2 K r x) (phi2 K r y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  show K.add (K.add (K.mul x1 y1) (K.neg (K.mul (castZ K 3) (K.mul x2 y2))))
      (K.mul (K.add (K.add (K.mul x1 y2) (K.mul x2 y1)) (K.mul x2 y2)) (K.add K.one (K.neg r)))
    = K.mul (K.add x1 (K.mul x2 (K.add K.one (K.neg r)))) (K.add y1 (K.mul y2 (K.add K.one (K.neg r))))
  calc _ = K.add (K.mul (K.add x1 (K.mul x2 (K.add K.one (K.neg r)))) (K.add y1 (K.mul y2 (K.add K.one (K.neg r)))))
          (K.neg (K.mul (K.mul x2 y2) (K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3)))) := by lib_ring
    _ = _ := by rw [hr]; lib_ring

theorem phi_norm (r : R) (hr : K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3) = K.zero) (x : R × R) :
    nO K x = K.mul (phi1 K r x) (phi2 K r x) := by
  obtain ⟨x1, x2⟩ := x
  show K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul (castZ K 3) (K.mul x2 x2))
    = K.mul (K.add x1 (K.mul x2 r)) (K.add x1 (K.mul x2 (K.add K.one (K.neg r))))
  calc _ = K.add (K.mul (K.add x1 (K.mul x2 r)) (K.add x1 (K.mul x2 (K.add K.one (K.neg r)))))
          (K.mul (K.mul x2 x2) (K.add (K.add (K.mul r r) (K.neg r)) (castZ K 3))) := by lib_ring
    _ = _ := by rw [hr]; lib_ring

/-- **φ is invertible**: with e (1 − 2r) = 1, x₂ = e (φ₂ − φ₁) and x₁ = φ₁ − x₂ r. -/
theorem phi_inv (r e : R) (he : K.mul e (K.add K.one (K.mul (castZ K (-2)) r)) = K.one) (x : R × R) :
    x.2 = K.mul e (K.add (phi2 K r x) (K.neg (phi1 K r x))) ∧
    x.1 = K.add (phi1 K r x) (K.neg (K.mul (K.mul e (K.add (phi2 K r x) (K.neg (phi1 K r x)))) r)) := by
  obtain ⟨x1, x2⟩ := x
  have e2 : K.mul e (K.add (phi2 K r (x1, x2)) (K.neg (phi1 K r (x1, x2)))) = x2 := by
    show K.mul e (K.add (K.add x1 (K.mul x2 (K.add K.one (K.neg r)))) (K.neg (K.add x1 (K.mul x2 r)))) = x2
    calc _ = K.mul x2 (K.mul e (K.add K.one (K.mul (castZ K (-2)) r))) := by lib_ring
      _ = x2 := by rw [he]; lib_ring
  refine ⟨e2.symm, ?_⟩
  rw [e2]
  show x1 = K.add (K.add x1 (K.mul x2 r)) (K.neg (K.mul x2 r))
  lib_ring

end SplitPhi11

#print axioms SplitPhi11.mO
#print axioms SplitPhi11.nO
#print axioms SplitPhi11.phi1
#print axioms SplitPhi11.phi2
#print axioms SplitPhi11.disc
#print axioms SplitPhi11.phi1_mul
#print axioms SplitPhi11.phi2_mul
#print axioms SplitPhi11.phi_norm
#print axioms SplitPhi11.phi_inv
