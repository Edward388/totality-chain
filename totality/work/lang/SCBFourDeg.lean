/-
  lang/SCBFourDeg — SC_MAP step S11-B6 (Fourier route): the Fourier map reverses degrees. For F of lang/SCBFourSg on
  the exterior model of dimension g (σ = φ on digit lists, lang/SCBFourPD, and deg e_s + deg e_σs = 2g, lang/SCBExtDeg):
      D t + D (φ t) = 2g                                                                           (deg_phs)
      f supported in degree k  ⇒  F f supported in degree 2g − k  (D t + k = 2g)                  (four_deg)
  so F maps H^k to H^(2g − k), as the Fourier–Mukai transform does on the cohomology of an abelian variety (up to the
  Beauville grading). B6 (algebraicity of F) stays open.
    deg_phs, four_deg
  Lean 4 core plus lang/SCBFourTop; proofs by rewriting, no axioms.
-/
import lang.SCBFourTop

namespace SCBFourDeg

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBFourSg SCBFourPD SCBExtDeg

section
variable {R : Type} (K : CRing R)

/-- **deg e_t + deg e_(φ t) = 2g.** -/
theorem deg_phs (g : Nat) (t : List Nat) (ht : Valid g t) : D t + D (phs t) = g + g := by
  rw [phs_sig t]
  exact deg_sig g t ht

/-- **F sends degree k to degree 2g − k.** -/
theorem four_deg (g k : Nat) (f : List Nat → R) (hf : ∀ u, Valid g u → f u ≠ K.zero → D u = k)
    (t : List Nat) (ht : Valid g t) (hne : Fs K f t ≠ K.zero) : D t + k = g + g := by
  have hv : Valid g (phs t) := by
    rw [phs_sig t]
    exact sig_valid g t ht
  have hnz : f (phs t) ≠ K.zero := fun h0 => hne (by
    show cn K (par (phs t)) (f (phs t)) = K.zero
    rw [h0]
    exact cn_zero K _)
  have hk := hf (phs t) hv hnz
  have hd := deg_phs g t ht
  rw [hk] at hd
  exact hd

end

end SCBFourDeg

#print axioms SCBFourDeg.deg_phs
#print axioms SCBFourDeg.four_deg
