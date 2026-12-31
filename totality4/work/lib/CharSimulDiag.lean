/-
  lib/CharSimulDiag.lean — T46 shared library, cycle 751 (G656): product of two matrices diagonalized by the same basis.

    mul_conj       PQ = QP = I ⇒ (PAQ)(PBQ) = P(AB)Q   (within size n)
    dg_mul         dg α · dg β = dg (αβ)
    c_mul_diag     PQ = I, PAQ = dg α, PBQ = dg β ⇒ c_k(AB) = e_k(α_iβ_i)   (any n, k)
  Lean 4 core only, no axioms.
-/
import lib.CharDsumDiag

namespace LibCharSimulDiag
open DetChain LibRing LibSum LibDet LibMat LibLegSum

variable {R : Type} (K : CRing R)

theorem mul_conj (n : Nat) (P A B Q : Nat → Nat → R)
    (hQP : ∀ i j, i < n → j < n → mmul (toSemi K) n Q P i j = idM K i j) (i j : Nat) (hj : j < n) :
    mmul (toSemi K) n (mmul (toSemi K) n (mmul (toSemi K) n P A) Q) (mmul (toSemi K) n (mmul (toSemi K) n P B) Q) i j
      = mmul (toSemi K) n (mmul (toSemi K) n P (mmul (toSemi K) n A B)) Q i j := by
  have hq : ∀ l, l < n → mmul (toSemi K) n Q (mmul (toSemi K) n (mmul (toSemi K) n P B) Q) l j = mmul (toSemi K) n B Q l j := by
    intro l hl
    refine Eq.trans (LibTracePowSim.mmul_assoc' K n Q (mmul (toSemi K) n P B) Q l j).symm ?_
    apply LibAdj.mmul_congr_l K n; intro c hc
    refine Eq.trans (LibTracePowSim.mmul_assoc' K n Q P B l c).symm ?_
    refine Eq.trans (LibAdj.mmul_congr_l K n _ (idM K) B l c (fun d hd => hQP l d hl hd)) ?_
    exact mmul_ident_l (toSemi K) n B hl c
  refine Eq.trans (LibTracePowSim.mmul_assoc' K n _ Q _ i j) ?_
  refine Eq.trans (LibAdj.mmul_congr_r K n _ _ (mmul (toSemi K) n B Q) i j hq) ?_
  refine Eq.trans (LibTracePowSim.mmul_assoc' K n (mmul (toSemi K) n P A) B Q i j).symm ?_
  apply LibAdj.mmul_congr_l K n; intro l _
  exact LibTracePowSim.mmul_assoc' K n P A B i l

theorem dg_mul (n : Nat) (α β : Nat → R) (i j : Nat) (hj : j < n) :
    mmul (toSemi K) n (LibCircDet.dg K α) (LibCircDet.dg K β) i j = LibCircDet.dg K (fun s => K.mul (α s) (β s)) i j := by
  show sum (toSemi K) (fun l => K.mul (LibCircDet.dg K α i l) (K.mul (β j) (idM K l j))) (rng n)
    = K.mul (K.mul (α j) (β j)) (idM K i j)
  rw [sum_ext_mem (toSemi K) _ (fun l => K.mul (indK (toSemi K) (decide (l = j))) (K.mul (LibCircDet.dg K α i l) (β j))) (rng n)
    (fun l _ => by
      show K.mul _ (K.mul (β j) (indK (toSemi K) (decide (l = j)))) = _
      generalize indK (toSemi K) (decide (l = j)) = d; generalize LibCircDet.dg K α i l = a; generalize β j = b; lib_ring)]
  rw [LibDetKernel.pick_rng K n j hj]
  show K.mul (K.mul (α j) (idM K i j)) (β j) = _
  generalize idM K i j = e; generalize α j = a; generalize β j = b; lib_ring

/-- **Simultaneous diagonalization: c_k(AB) = e_k(α_iβ_i).** -/
theorem c_mul_diag (n k : Nat) (A B P Q : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hA : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P A) Q i j = LibCircDet.dg K α i j)
    (hB : ∀ i j, i < n → j < n → mmul (toSemi K) n (mmul (toSemi K) n P B) Q i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k n (mmul (toSemi K) n A B) = LibTriCoefAll.esym K n k (fun s => K.mul (α s) (β s)) := by
  have hQP := LibCharPowDiag.qp_of_pq K n P Q hPQ
  rw [← LibCharSim.c_sim K n k P Q (mmul (toSemi K) n A B) hPQ, ← LibCharKronDiag.c_cdg K k n (fun s => K.mul (α s) (β s))]
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  refine (mul_conj K n P A B Q hQP i j hj).symm.trans ?_
  refine Eq.trans (LibAdj.mmul_congr_l K n _ (LibCircDet.dg K α) _ i j (fun l hl => hA i l hi hl)) ?_
  refine Eq.trans (LibAdj.mmul_congr_r K n _ _ (LibCircDet.dg K β) i j (fun l hl => hB l j hl hj)) ?_
  exact dg_mul K n α β i j hj

end LibCharSimulDiag

#print axioms LibCharSimulDiag.mul_conj
#print axioms LibCharSimulDiag.c_mul_diag

#print axioms LibCharSimulDiag.dg_mul
