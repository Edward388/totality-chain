/-
  lang/SCBFourInv — SC_MAP step S11-B6, Fourier route: Fourier inversion on the exterior model. For the signed Fourier
  map F of lang/SCBFourSg (F e_s = ε(s) e_(φ s), φ: 0 ↔ 3, 1 ↔ 2),
      F (F f) = (−1)^g f      on valid digit lists of length g                                  (four_inv)
  (each factor contributes ε(φ d) ε(d) = −1), the shape of Mukai's inversion F ∘ F = (−1)^g [−1]^* in this model. With
  four_inv and fourS_conj: F is invertible and Λ = (−1)^(g−1) F L F^{-1} up to the sign (−1)^g. B6 stays open (the
  algebraicity of exp θ).
    four_inv
  Lean 4 core plus lang/SCBFourSg; proofs by hand, no axioms.
-/
import lang.SCBFourSg

namespace SCBFourInv

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBFourSg

section
variable {R : Type} (K : CRing R)

/-- **F (F f) = (−1)^g f.** -/
theorem four_inv (g : Nat) (f : List Nat → R) (t : List Nat) (ht : Valid g t) : Fs K (Fs K f) t = cn K (pg g) (f t) := by
  show cn K (par (phs t)) (cn K (par (phs (phs t))) (f (phs (phs t)))) = cn K (pg g) (f t)
  rw [phs_phs t, ← cn_bx, par_pair g t ht]

end

end SCBFourInv

#print axioms SCBFourInv.four_inv
