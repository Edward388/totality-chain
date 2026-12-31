/-
  lib/SU2.lean — T46 shared library, cycle 436 (G103): the two sequences of a 2×2, s (power sums) and u (continuant, trace of Sym^k).

  Any commutative ring, t, d:
    s_k (Psum2.s):  s_0 = 2, s_1 = t, s_{k+2} = t s_{k+1} − d s_k        (tr A^k)
    u_k (Pow2.uw):  u_0 = 1, u_{−1} = 0, u_{k+1} = t u_k − d u_{k−1}     (A^{k+1} = u_k A − d u_{k−1} I)
    s_u        s_{k+1} = u_{k+1} − d u_{k−1}       (u_{−1} = 0 at k = 0)
    s_zero     s_0 = 2 u_0
  (Satake: α^k + β^k = h_k(α,β) − αβ h_{k−2}(α,β); relation between traces of symmetric powers and power sums.)
  Lean 4 core only, no axioms.
-/
import lib.VietaEsym

namespace LibSU2
open DetChain LibRing LibPsum2 LibPow2

variable {R : Type} (K : CRing R) (t d : R)

theorem s_u_aux : ∀ k,
    s K t d (k + 1) = K.add (uw K t d (k + 1)).1 (K.neg (K.mul d (uw K t d k).2))
    ∧ s K t d (k + 2) = K.add (uw K t d (k + 2)).1 (K.neg (K.mul d (uw K t d (k + 1)).2))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show t = K.add (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))) (K.neg (K.mul d K.zero)); lib_ring
    · show K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))
        = K.add (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))) (K.neg (K.mul d K.one))
      lib_ring
  | k + 1 => by
    have ⟨h1, h2⟩ := s_u_aux k
    refine ⟨h2, ?_⟩
    show K.add (K.mul t (s K t d (k + 2))) (K.neg (K.mul d (s K t d (k + 1)))) = _
    rw [h1, h2]
    show _ = K.add (K.add (K.mul t (uw K t d (k + 2)).1) (K.neg (K.mul d (uw K t d (k + 2)).2))) (K.neg (K.mul d (uw K t d (k + 2)).2))
    show K.add (K.mul t (K.add (uw K t d (k + 2)).1 (K.neg (K.mul d (uw K t d k).1))))
        (K.neg (K.mul d (K.add (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2))) (K.neg (K.mul d (uw K t d k).2)))))
      = K.add (K.add (K.mul t (uw K t d (k + 2)).1) (K.neg (K.mul d (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2))))))
        (K.neg (K.mul d (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2)))))
    generalize (uw K t d (k + 2)).1 = P
    generalize (uw K t d k).1 = Q
    generalize (uw K t d k).2 = W
    lib_ring

/-- **s_{k+1} = u_{k+1} − d u_{k−1}.** -/
theorem s_u (k : Nat) : s K t d (k + 1) = K.add (uw K t d (k + 1)).1 (K.neg (K.mul d (uw K t d k).2)) := (s_u_aux K t d k).1

theorem s_zero : s K t d 0 = K.mul (K.add K.one K.one) (uw K t d 0).1 := by
  show K.add K.one K.one = K.mul (K.add K.one K.one) K.one; lib_ring

end LibSU2

#print axioms LibSU2.s_u
#print axioms LibSU2.s_zero

#print axioms LibSU2.s_u_aux
