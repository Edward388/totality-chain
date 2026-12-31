/-
  lang/SCBExtLefTr1 — SC_MAP step S4h on the exterior model (g = 1): the Lefschetz supertrace of correspondences.
  With str(M) = Σ_a (−1)^(deg a) M_(a a) over the digits 0, 1, 2, 3 of degrees 0, 1, 1, 2:
      str corr[Δ] = 0          (the self-intersection of the diagonal, χ(E) = 0)                   (str_diag)
      str corr[Γ_(−1)] = 4     (the 4 fixed points of [−1], the 2-torsion points)                  (str_neg)
  using lang/SCBExtDiag1 and lang/SCBExtGraphNeg1 (exterior model only; S4 stays open).
    str_diag, str_neg
  Lean 4 core plus lang/SCBExtGraphNeg1; proofs by rewriting and lib_ring, no axioms.
-/
import lang.SCBExtGraphNeg1

namespace SCBExtLefTr1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- **The supertrace of the diagonal is 0 = χ(E).** -/
theorem str_diag : (K.add (K.add (K.add (corr K (SCBExtDiag1.dT K) 0 0) (K.neg (corr K (SCBExtDiag1.dT K) 1 1))) (K.neg (corr K (SCBExtDiag1.dT K) 2 2))) (corr K (SCBExtDiag1.dT K) 3 3)) = K.zero := by
  rw [SCBExtDiag1.diag_00 K, SCBExtDiag1.diag_11 K, SCBExtDiag1.diag_22 K, SCBExtDiag1.diag_33 K]
  lib_ring

/-- **The supertrace of the graph of [−1] is 4, its number of fixed points.** -/
theorem str_neg : (K.add (K.add (K.add (corr K (SCBExtGraphNeg1.gN K) 0 0) (K.neg (corr K (SCBExtGraphNeg1.gN K) 1 1))) (K.neg (corr K (SCBExtGraphNeg1.gN K) 2 2))) (corr K (SCBExtGraphNeg1.gN K) 3 3))
    = K.add (K.add (K.add K.one K.one) K.one) K.one := by
  rw [SCBExtGraphNeg1.gneg_00 K, SCBExtGraphNeg1.gneg_11 K, SCBExtGraphNeg1.gneg_22 K, SCBExtGraphNeg1.gneg_33 K]
  lib_ring

end

end SCBExtLefTr1

#print axioms SCBExtLefTr1.str_diag
#print axioms SCBExtLefTr1.str_neg
