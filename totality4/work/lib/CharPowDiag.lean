/-
  lib/CharPowDiag.lean — T46 shared library, cycle 746 (G645, G646): a right inverse is a left inverse; power coefficients of diagonalizable matrices.

    qp_of_pq     PQ = I (n×n, any commutative ring) ⇒ QP = I
    c_pow_diag   PQ = I, PAQ = dg α ⇒ c_k(A^m) = e_k(α₀^m, …, α_{n−1}^m)   (any n, k, m)
  Lean 4 core only, no axioms.
-/
import lib.CharKronDiag
import lib.TracePowSim

namespace LibCharPowDiag
open DetChain LibRing LibSum LibDet LibMat

variable {R : Type} (K : CRing R)

/-- **A right inverse is a left inverse.** -/
theorem qp_of_pq (n : Nat) (P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j) :
    ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j := by
  have hd : K.mul (det K n P) (det K n Q) = K.one := by
    rw [← LibDetMul.det_mul]
    exact (det_ext K n _ _ hPQ).trans (det_ident K n)
  have hL : ∀ i k, i < n → k < n → mmul (toSemi K) n (fun a b => K.mul (det K n Q) (LibAdj.adj K n P a b)) P i k = idM K i k := by
    intro i k hi hk
    have ha := LibAdj.adj_left K n P (det K n Q) hd i k hi hk
    calc mmul (toSemi K) n (fun a b => K.mul (det K n Q) (LibAdj.adj K n P a b)) P i k
        = K.mul (det K n Q) (mmul (toSemi K) n (LibAdj.adj K n P) P i k) := by
          show sum (toSemi K) (fun j => K.mul (K.mul (det K n Q) (LibAdj.adj K n P i j)) (P j k)) (rng n)
            = K.mul (det K n Q) (sum (toSemi K) (fun j => K.mul (LibAdj.adj K n P i j) (P j k)) (rng n))
          refine Eq.trans ?_ (mul_sum (toSemi K) (det K n Q) (fun j => K.mul (LibAdj.adj K n P i j) (P j k)) (rng n)).symm
          apply sum_ext (toSemi K); intro j
          show K.mul (K.mul (det K n Q) (LibAdj.adj K n P i j)) (P j k) = K.mul (det K n Q) (K.mul (LibAdj.adj K n P i j) (P j k))
          exact K.mul_assoc _ _ _
      _ = K.mul (det K n Q) (K.mul (idM K i k) (det K n P)) := by rw [ha]
      _ = K.mul (idM K i k) (K.mul (det K n P) (det K n Q)) := by
          generalize det K n Q = q; generalize det K n P = p; generalize idM K i k = e; lib_ring
      _ = idM K i k := by rw [hd]; generalize idM K i k = e; lib_ring
  have heq := LibAdj.left_eq_right K n P _ Q hL hPQ
  intro i k hi hk
  exact (LibAdj.mmul_congr_l K n Q _ P i k (fun j hj => (heq i j hi hj).symm)).trans (hL i k hi hk)

/-- **c_k(A^m) = e_k(α^m).** -/
theorem c_pow_diag (n k m : Nat) (A P Q : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hD : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k n (mpow (toSemi K) n A m) = LibTriCoefAll.esym K n k (fun i => pw K (α i) m) := by
  have hQP := qp_of_pq K n P Q hPQ
  rw [← LibCharSim.c_sim K n k P Q (mpow (toSemi K) n A m) hPQ, ← LibCharKronDiag.c_cdg K k n (fun i => pw K (α i) m)]
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  exact (LibTracePowSim.pow_conj K n P A Q hPQ hQP m i j hi hj).symm.trans
    ((LibTracePowSim.mpow_congr K n _ _ hD m i j hi hj).trans (LibTracePowSim.dg_pow K n α m i j hi hj))

end LibCharPowDiag

#print axioms LibCharPowDiag.qp_of_pq
#print axioms LibCharPowDiag.c_pow_diag
