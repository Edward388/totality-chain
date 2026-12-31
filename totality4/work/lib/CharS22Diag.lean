/-
  lib/CharS22Diag.lean — T46 shared library, cycle 754 (G653): coefficients of Sym²A ⊗ Sym²A for diagonalizable 2×2.

    s2_conj3      PQ = I ⇒ Sym²P·Sym²Q = I,  Sym²P·Sym²A·Sym²Q = Sym²(PAQ)   (inside 3×3)
    c_s22_diag    PQ = I, PAQ = dg α ⇒ c_k(fl(Sym²A ⊗ Sym²A)) = e_k(g2(α)_i·g2(α)_j)   (any k)
  Lean 4 core only, no axioms.
-/
import lib.CharKronTriPow

namespace LibCharS22Diag
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibSym2

variable {R : Type} (K : CRing R)

theorem s2_pq (P Q : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (i j : Nat) (hi : i < 3) (hj : j < 3) : mmul (toSemi K) 3 (s2 K P) (s2 K Q) i j = idM K i j := by
  rw [← s2_mul K P Q i j hi hj, s2_congr K _ (idM K) (fun a b ha hb => hPQ a b ha hb), LibSymConj.s2_id K i j hi hj]

theorem s2_conj3 (P A Q : Nat → Nat → R) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j = s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j :=
  ((s2_mul K (mmul (toSemi K) 2 P A) Q i j hi hj).trans
    (LibAdj.mmul_congr_l K 3 _ (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j (fun l hl => s2_mul K P A i l hi hl))).symm

/-- **Diagonalizable 2×2: c_k(Sym²A ⊗ Sym²A) = e_k(g2_i·g2_j).** -/
theorem c_s22_diag (k : Nat) (A P Q : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k (3 * 3) (fl 3 (kron K (s2 K A) (s2 K A)))
      = LibTriCoefAll.esym K (3 * 3) k (LibRSDiag.γ K 3 (LibCharSymDiag.g2 K α) (LibCharSymDiag.g2 K α)) := by
  have hD3 : ∀ i j, i < 3 → j < 3 → mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j
      = LibCircDet.dg K (LibCharSymDiag.g2 K α) i j := fun i j hi hj =>
    (s2_conj3 K P A Q i j hi hj).trans ((LibCharSymDiag.s2_congr_lt K _ (LibCircDet.dg K α) hD i j).trans
      (LibCharCGDiag.s2_dg K α i j hi hj))
  exact LibCharKronDiag.c_kron_diag K 2 2 k (s2 K A) (s2 K P) (s2 K Q) (s2 K A) (s2 K P) (s2 K Q)
    (LibCharSymDiag.g2 K α) (LibCharSymDiag.g2 K α) (s2_pq K P Q hPQ) (s2_pq K P Q hPQ) hD3 hD3

end LibCharS22Diag

#print axioms LibCharS22Diag.c_s22_diag

#print axioms LibCharS22Diag.s2_pq
#print axioms LibCharS22Diag.s2_conj3
