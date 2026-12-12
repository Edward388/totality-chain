/-
  lib/DsumSim.lean — T46 shared library, cycle 496 (G158): similarity invariance of the local factor of a direct sum.

  Any commutative ring, A, P, Q (n×n), B, P', Q' (m×m), PQ = I, P'Q' = I:
    dsum_sim    det(I − x((PAQ) ⊕ (P'BQ'))) = det(I − x(A ⊕ B))
  (Product of the two factors by EulerSum.det_dsum_euler, each by SimInv.det_sim.)
  Lean 4 core only, no axioms.
-/
import lib.KronSim

namespace LibDsumSim
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R)

/-- **det(I − x(PAQ ⊕ P'BQ')) = det(I − x(A ⊕ B)).** -/
theorem dsum_sim (n m : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hPQ' : ∀ i j, i < m → j < m → mmul (toSemi K) m P' Q' i j = idM K i j) (x : R) :
    det K (n + m) (imx K (dsum K (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) (mmul (toSemi K) m (mmul (toSemi K) m P' B) Q') n) x)
      = det K (n + m) (imx K (dsum K A B n) x) := by
  refine Eq.trans (det_dsum_euler K (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) (mmul (toSemi K) m (mmul (toSemi K) m P' B) Q') n m x) ?_
  rw [det_dsum_euler K A B n m x, LibSimInv.det_sim K n P A Q x hPQ, LibSimInv.det_sim K m P' B Q' x hPQ']

end LibDsumSim

#print axioms LibDsumSim.dsum_sim
