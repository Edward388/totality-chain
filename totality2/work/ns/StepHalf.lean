/-
  ns/StepHalf.lean — T37 cycle 1057 (goal G656a): one implicit-viscosity step of size 2k against two steps of size k,
  exact identity, over any commutative ring (componentwise). With x = kνw and
    (1 + 2x) a₁ = a₀ + 2k N₀,     (1 + x) b₁ = a₀ + k N₀,     (1 + x) b₂ = b₁ + k N₁,
  the defect satisfies
    half_defect   (1 + 2x)(1 + x)²(a₁ − b₂) = x² a₀ + k(N₀ − N₁) + kx(2N₀ − 3N₁) + 2k x²(N₀ − N₁).
  So the one-step/two-step difference is of order k² once N₀ − N₁ = O(k) (Lipschitz force, a₀ − b₁ = O(k)) —
  the consistency step for h → 0 (G656b, c).

  Lean 4 core plus ns/EnstStep (StepC), lib/RingTac.
-/
import ns.EnstStep

namespace StepHalf
open DetChain NSChain LibRing EnstStep

section Gen
variable {R : Type} (K : CRing R)

theorem half_defect (k ν w a0 a1 b1 b2 N0 N1 : R)
    (h1 : K.mul (K.add K.one (K.mul (K.mul (K.add k k) ν) w)) a1 = K.add a0 (K.mul (K.add k k) N0))
    (h2 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b1 = K.add a0 (K.mul k N0))
    (h3 : K.mul (K.add K.one (K.mul (K.mul k ν) w)) b2 = K.add b1 (K.mul k N1)) :
    K.mul (K.mul (K.add K.one (K.mul (K.mul (K.add k k) ν) w))
        (K.mul (K.add K.one (K.mul (K.mul k ν) w)) (K.add K.one (K.mul (K.mul k ν) w)))) (K.add a1 (K.neg b2))
      = K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) a0)
          (K.mul k (K.add N0 (K.neg N1))))
          (K.mul (K.mul k (K.mul (K.mul k ν) w)) (K.add (K.add N0 N0) (K.neg (K.add (K.add N1 N1) N1)))))
        (K.mul (K.mul (K.add k k) (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w))) (K.add N0 (K.neg N1))) := by
  generalize hx : K.mul (K.mul k ν) w = x at h2 h3
  have hx2 : K.mul (K.mul (K.add k k) ν) w = K.add x x := by rw [← hx]; lib_ring
  rw [hx2] at h1
  rw [hx2]
  -- (1+2x)(1+x)² a₁ = (1+x)²(a₀ + 2kN₀)
  have ea : K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) a1
      = K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.add a0 (K.mul (K.add k k) N0)) := by
    rw [← h1]; lib_ring
  -- (1+2x)(1+x)² b₂ = (1+2x)(a₀ + kN₀ + k(1+x)N₁)
  have eb : K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) b2
      = K.mul (K.add K.one (K.add x x)) (K.add (K.add a0 (K.mul k N0)) (K.mul (K.mul k (K.add K.one x)) N1)) := by
    have : K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) b2
        = K.mul (K.add K.one (K.add x x)) (K.add (K.mul (K.add K.one x) b1) (K.mul (K.mul k (K.add K.one x)) N1)) := by
      calc _ = K.mul (K.mul (K.add K.one (K.add x x)) (K.add K.one x)) (K.mul (K.add K.one x) b2) := by lib_ring
        _ = K.mul (K.mul (K.add K.one (K.add x x)) (K.add K.one x)) (K.add b1 (K.mul k N1)) := by rw [h3]
        _ = _ := by lib_ring
    rw [this, h2]
  have e : K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) (K.add a1 (K.neg b2))
      = K.add (K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) a1)
          (K.neg (K.mul (K.mul (K.add K.one (K.add x x)) (K.mul (K.add K.one x) (K.add K.one x))) b2)) := by lib_ring
  rw [e, ea, eb]; lib_ring

end Gen

end StepHalf

#print axioms StepHalf.half_defect
