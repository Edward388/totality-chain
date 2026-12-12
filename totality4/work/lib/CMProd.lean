/-
  lib/CMProd.lean — T46 shared library (G2269, for agent1 T48/T50): the product half of the multiplicativity of CM
  theta series.  In R[ω], ω² = ω − k (lib/QuadT.tR with t = 1, n = k), D = 4k − 1, residue res x = x₁ + 2k x₂:
    prod_norm_res   if res x = s₁² + D q₁ and res y = s₂² + D q₂ (x, y normalized: residues are squares mod D), then
                    N(xy) = N x · N y  and  res(xy) = (s₁s₂)² + D·(q₁s₂² + s₁²q₂ + D q₁q₂ − k x₂y₂)
  so (α, β) ↦ αβ sends normalized elements of norms m, n to normalized elements of norm mn.  (Injectivity and
  surjectivity onto norm mn for coprime m, n is unique factorization in ℤ[ω], class number one: left open.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CMNormHom

namespace LibCMProd
open DetChain LibRing LibQuadT LibCMNormHom

variable {R : Type} (K : CRing R)

/-- D = 4k − 1 -/
def D (k : R) : R := sub K (K.add (K.add k k) (K.add k k)) K.one

theorem prod_norm_res (k s1 s2 q1 q2 : R) (x y : R × R)
    (hx : res K (K.add k k) x = K.add (K.mul s1 s1) (K.mul (D K k) q1))
    (hy : res K (K.add k k) y = K.add (K.mul s2 s2) (K.mul (D K k) q2)) :
    nT K K.one k ((tR K K.one k).mul x y) = K.mul (nT K K.one k x) (nT K K.one k y) ∧
    res K (K.add k k) ((tR K K.one k).mul x y) =
      K.add (K.mul (K.mul s1 s2) (K.mul s1 s2))
        (K.mul (D K k) (sub K (K.add (K.add (K.mul q1 (K.mul s2 s2)) (K.mul (K.mul s1 s1) q2)) (K.mul (D K k) (K.mul q1 q2)))
          (K.mul k (K.mul x.2 y.2)))) := by
  refine ⟨nT_mul K K.one k x y, ?_⟩
  rw [res_mul_d, hx, hy]
  dsimp only [D, sub]; lib_ring

end LibCMProd

#print axioms LibCMProd.prod_norm_res
