/-
  lib/CharKronDiag.lean — T46 shared library, cycle 745 (G643, G644): coefficients of the Kronecker product of two diagonalizable matrices.

    c_cdg          c_k(dg γ) = e_k(γ)          (CircDet.dg γ = γ_t·δ_st)
    c_kron_diag    PQ = I, P'Q' = I, PAQ = dg α, P'BQ' = dg β ⇒ c_k(fl(A⊗B)) = e_k(α_iβ_j)  (any n, m, k)
  (the change of basis fl(P⊗P')·fl(Q⊗Q') = I and fl(P⊗P')fl(A⊗B)fl(Q⊗Q') = fl(PAQ⊗P'BQ') are already used in KronSim; here via c_kron_sim.)
  Lean 4 core only, no axioms.
-/
import lib.CharDiagz
import lib.RSDiag

namespace LibCharKronDiag
open DetChain LibRing LibSum LibDet LibKron LibKronDetGen LibDivModOwn

variable {R : Type} (K : CRing R)

/-- **c_k(dg γ) = e_k(γ).** -/
theorem c_cdg (k n : Nat) (γ : Nat → R) : LibCharPolyC.c K k n (LibCircDet.dg K γ) = LibTriCoefAll.esym K n k γ := by
  rw [LibTriCoefAll.c_diag K k n (LibCircDet.dg K γ) (fun s t h => by
    show K.mul (γ t) (LibLegSum.indK (toSemi K) (decide (s = t))) = K.zero
    rw [decide_eq_false h]; show K.mul (γ t) K.zero = K.zero; generalize γ t = a; lib_ring)]
  exact LibDegSubsets.SG_congr K n k _ _ (fun f => by
    generalize LibPrincMinor.selL n f = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show K.mul (K.mul (γ a) (LibLegSum.indK (toSemi K) (decide (a = a)))) _ = K.mul (γ a) _
      rw [ih, decide_eq_true rfl]; show K.mul (K.mul (γ a) K.one) _ = _
      generalize γ a = u; generalize LibTriCoefAll.prodL K γ l = v; lib_ring)

/-- **Diagonalizable A, B: c_k(A⊗B) = e_k(α_iβ_j).** -/
theorem c_kron_diag (n' m' k : Nat) (A P Q B P' Q' : LibMat.Mat R) (α β : Nat → R)
    (hPQ : ∀ i j, i < n' + 1 → j < n' + 1 → LibMat.mmul (toSemi K) (n' + 1) P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m' + 1 → j < m' + 1 → LibMat.mmul (toSemi K) (m' + 1) P' Q' i j = idM K i j)
    (hD : ∀ i j, i < n' + 1 → j < n' + 1 → LibMat.mmul (toSemi K) (n' + 1) (LibMat.mmul (toSemi K) (n' + 1) P A) Q i j = LibCircDet.dg K α i j)
    (hD' : ∀ i j, i < m' + 1 → j < m' + 1 → LibMat.mmul (toSemi K) (m' + 1) (LibMat.mmul (toSemi K) (m' + 1) P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K A B))
      = LibTriCoefAll.esym K ((m' + 1) * (n' + 1)) k (LibRSDiag.γ K (m' + 1) α β) := by
  rw [← LibCharKron.c_kron_sim K n' m' k A P Q B P' Q' hPQ hPQ', ← c_cdg K k _ (LibRSDiag.γ K (m' + 1) α β)]
  apply LibCharDiagz.c_ext_all; intro p q hp hq
  refine Eq.trans ?_ (LibRSDiag.fl_diag K m' α β p q)
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
  have ⟨hq1, hq2⟩ := LibKronSim.rng2 n' m' q hq
  show K.mul (LibMat.mmul (toSemi K) (n' + 1) (LibMat.mmul (toSemi K) (n' + 1) P A) Q (dm (m' + 1) p).1 (dm (m' + 1) q).1)
      (LibMat.mmul (toSemi K) (m' + 1) (LibMat.mmul (toSemi K) (m' + 1) P' B) Q' (dm (m' + 1) p).2 (dm (m' + 1) q).2)
    = K.mul (LibCircDet.dg K α (dm (m' + 1) p).1 (dm (m' + 1) q).1) (LibCircDet.dg K β (dm (m' + 1) p).2 (dm (m' + 1) q).2)
  rw [hD _ _ hp1 hq1, hD' _ _ hp2 hq2]

end LibCharKronDiag

#print axioms LibCharKronDiag.c_cdg
#print axioms LibCharKronDiag.c_kron_diag
