/-
  lang/ConjSeq — compatibility of the conjugate roots across precisions (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-6a).
  The layer root sequence ρ_N of H (lang/RootSeqLayer) satisfies ρ_(N+1) ≡ ρ_N modulo ℓ^N; the conjugate numerators
  P(ρ_N) = ℓ^k w_N (lang/ConjRoot) and the inverses u′_N of the unit part then stay compatible up to the shift k:
      p(x + m e) = p(x) + m E                                                                       (ev_cong)
      ℓ^k w = z, ℓ^k w′ = z′, z′ = z + ℓ^(k+N) e  ⇒  w′ = w + ℓ^N e        (ℓ not a zero divisor)   (w_compat)
      (a + m e)(b + m f) = a b + m (e b + a f + m e f)                                              (mul_cong)
  so the roots u′_N w_N modulo ℓ^(N−k) form a compatible sequence (after reindexing N ↦ N + k).
    ev_cong, w_compat, mul_cong
  Lean 4 core plus lang/SatIC, lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import lang.SatIC
import lib.Poly

namespace ConjSeq

open DetChain LibRing HomVal SatIC
open LibPoly (ev)

section
variable {R : Type} (K : CRing R)

/-- **polynomials preserve congruences.** -/
theorem ev_cong (x m e : R) : ∀ p : List R, Exists fun E : R => ev K p (K.add x (K.mul m e)) = K.add (ev K p x) (K.mul m E)
  | [] => ⟨K.zero, by show K.zero = K.add K.zero (K.mul m K.zero); lib_ring⟩
  | c :: p => by
    obtain ⟨E, hE⟩ := ev_cong x m e p
    refine ⟨K.add (K.mul x E) (K.mul e (K.add (ev K p x) (K.mul m E))), ?_⟩
    show K.add c (K.mul (K.add x (K.mul m e)) (ev K p (K.add x (K.mul m e))))
      = K.add (K.add c (K.mul x (ev K p x))) (K.mul m (K.add (K.mul x E) (K.mul e (K.add (ev K p x) (K.mul m E)))))
    rw [hE]
    lib_ring

/-- **the quotients by ℓ^k are compatible with precision shifted by k.** -/
theorem w_compat (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero) (k N : Nat) (w w' z z' e : R)
    (hw : z = K.mul (pw K l k) w) (hw' : z' = K.mul (pw K l k) w') (hz : z' = K.add z (K.mul (pw K l (k + N)) e)) :
    w' = K.add w (K.mul (pw K l N) e) := by
  apply cancel_eq K l hnzd k
  rw [← hw', hz, hw, pw_add']
  lib_ring

/-- products of congruent elements are congruent. -/
theorem mul_cong (a b m e f : R) :
    K.mul (K.add a (K.mul m e)) (K.add b (K.mul m f))
      = K.add (K.mul a b) (K.mul m (K.add (K.add (K.mul e b) (K.mul a f)) (K.mul m (K.mul e f)))) := by
  lib_ring

end

end ConjSeq

#print axioms ConjSeq.ev_cong
#print axioms ConjSeq.w_compat
#print axioms ConjSeq.mul_cong
