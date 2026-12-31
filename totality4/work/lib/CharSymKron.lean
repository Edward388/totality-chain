/-
  lib/CharSymKron.lean — T46 shared library, cycle 755 (G658–G661): coefficients of Sym^aA ⊗ Sym^bB (each a diagonalizable 2×2, a, b ≤ 3).

    s3_pq, s3_conj4, s3_dg     Sym³ change of basis, Sym³(dg α) = dg(g3 α)
    s2_D, s3_D                 Sym^mP·Sym^mA·Sym^mQ = dg(g_m α)
    c_sym_a_b                  c_k(Sym^aA ⊗ Sym^bB) = e_k(g_a(α)_i·g_b(β)_j)   (any k; (a, b) ≠ (1, 1))
  Lean 4 core only, no axioms.
-/
import lib.CharS22Diag

namespace LibCharSymKron
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R)

theorem s3_pq (P Q : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (i j : Nat) (hi : i < 4) (hj : j < 4) : mmul (toSemi K) 4 (s3 K P) (s3 K Q) i j = idM K i j := by
  rw [← LibSym3Mul.s3_mul K P Q i j hi hj, LibSym3Mul.s3_congr K _ (idM K) (fun a b ha hb => hPQ a b ha hb), LibSymConj.s3_id K i j hi hj]

theorem s3_conj4 (P A Q : Nat → Nat → R) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    mmul (toSemi K) 4 (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j = s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j :=
  ((LibSym3Mul.s3_mul K (mmul (toSemi K) 2 P A) Q i j hi hj).trans
    (LibAdj.mmul_congr_l K 4 _ (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j (fun l hl => LibSym3Mul.s3_mul K P A i l hi hl))).symm

theorem s3_dg (α : Nat → R) (j l : Nat) (hj : j < 4) (hl : l < 4) :
    s3 K (LibCircDet.dg K α) j l = LibCircDet.dg K (LibCharSymDiag.g3 K α) j l := by
  rcases LibSym3Mul.four j hj with rfl | rfl | rfl | rfl <;> rcases LibSym3Mul.four l hl with rfl | rfl | rfl | rfl
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one)) (K.mul (α 0) K.one))) (K.mul K.one K.one))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 0)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one))) (K.mul K.one (K.mul (α 1) K.zero)))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul (α 0) K.one)) (K.mul K.one (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 0) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul K.one (K.mul (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero)) (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 1) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one))) (K.mul K.one K.one))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one))) (K.mul (K.mul (α 1) K.one) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.one)) (K.mul K.one (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul K.one (K.mul (α 0) K.one)) (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.zero)))) (K.mul K.one (K.mul (K.mul (K.mul (α 0) K.zero) K.one) (K.mul K.one (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero)))))) = (K.mul (K.mul (K.mul (α 0) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul (α 1) K.one) (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 1) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) (K.mul (α 0) K.one)) (K.mul K.one K.one))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.one)) (K.mul (K.mul (α 1) K.one) K.one))) (K.mul K.one (K.mul (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) K.one) (K.mul K.one (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (α 0) K.one)) (K.mul (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (α 0) K.zero) K.one) (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.zero))))) = (K.mul (K.mul (K.mul (α 0) (α 1)) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) (K.mul (α 1) K.zero)))) = (K.mul (K.mul (K.mul (α 1) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) (K.mul (α 0) K.zero)) K.one) (K.mul K.one K.one))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) K.one) (K.mul (K.mul (α 1) K.one) K.one))) = (K.mul (K.mul (K.mul (α 0) (α 0)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul (α 0) K.zero) K.one) (K.mul (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) K.one))) = (K.mul (K.mul (K.mul (α 0) (α 1)) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) (K.mul (α 1) K.one)) K.one))) = (K.mul (K.mul (K.mul (α 1) (α 1)) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring

theorem s2_D (P A Q : Nat → Nat → R) (α : Nat → R)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    ∀ i j, i < 3 → j < 3 → mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j
      = LibCircDet.dg K (LibCharSymDiag.g2 K α) i j := fun i j hi hj =>
  (LibCharS22Diag.s2_conj3 K P A Q i j hi hj).trans ((LibCharSymDiag.s2_congr_lt K _ (LibCircDet.dg K α) hD i j).trans
    (LibCharCGDiag.s2_dg K α i j hi hj))

theorem s3_D (P A Q : Nat → Nat → R) (α : Nat → R)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    ∀ i j, i < 4 → j < 4 → mmul (toSemi K) 4 (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j
      = LibCircDet.dg K (LibCharSymDiag.g3 K α) i j := fun i j hi hj =>
  (s3_conj4 K P A Q i j hi hj).trans ((LibCharSymDiag.s3_congr_lt K _ (LibCircDet.dg K α) hD i j).trans
    (s3_dg K α i j hi hj))

/-- **Sym^1A ⊗ Sym^2B (each a diagonalizable 2×2).** -/
theorem c_sym_1_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (3 * 2) (fl 3 (kron K A (s2 K B)))
      = LibTriCoefAll.esym K (3 * 2) k (LibRSDiag.γ K 3 α (LibCharSymDiag.g2 K β)) :=
  LibCharKronDiag.c_kron_diag K 1 2 k A P Q (s2 K B) (s2 K P') (s2 K Q') α (LibCharSymDiag.g2 K β)
    hPQ (LibCharS22Diag.s2_pq K P' Q' hPQ') hD (s2_D K P' B Q' β hD')

/-- **Sym^1A ⊗ Sym^3B (each a diagonalizable 2×2).** -/
theorem c_sym_1_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (4 * 2) (fl 4 (kron K A (s3 K B)))
      = LibTriCoefAll.esym K (4 * 2) k (LibRSDiag.γ K 4 α (LibCharSymDiag.g3 K β)) :=
  LibCharKronDiag.c_kron_diag K 1 3 k A P Q (s3 K B) (s3 K P') (s3 K Q') α (LibCharSymDiag.g3 K β)
    hPQ (s3_pq K P' Q' hPQ') hD (s3_D K P' B Q' β hD')

/-- **Sym^2A ⊗ Sym^1B (each a diagonalizable 2×2).** -/
theorem c_sym_2_1 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (2 * 3) (fl 2 (kron K (s2 K A) B))
      = LibTriCoefAll.esym K (2 * 3) k (LibRSDiag.γ K 2 (LibCharSymDiag.g2 K α) β) :=
  LibCharKronDiag.c_kron_diag K 2 1 k (s2 K A) (s2 K P) (s2 K Q) B P' Q' (LibCharSymDiag.g2 K α) β
    (LibCharS22Diag.s2_pq K P Q hPQ) hPQ' (s2_D K P A Q α hD) hD'

/-- **Sym^2A ⊗ Sym^2B (each a diagonalizable 2×2).** -/
theorem c_sym_2_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (3 * 3) (fl 3 (kron K (s2 K A) (s2 K B)))
      = LibTriCoefAll.esym K (3 * 3) k (LibRSDiag.γ K 3 (LibCharSymDiag.g2 K α) (LibCharSymDiag.g2 K β)) :=
  LibCharKronDiag.c_kron_diag K 2 2 k (s2 K A) (s2 K P) (s2 K Q) (s2 K B) (s2 K P') (s2 K Q') (LibCharSymDiag.g2 K α) (LibCharSymDiag.g2 K β)
    (LibCharS22Diag.s2_pq K P Q hPQ) (LibCharS22Diag.s2_pq K P' Q' hPQ') (s2_D K P A Q α hD) (s2_D K P' B Q' β hD')

/-- **Sym^2A ⊗ Sym^3B (each a diagonalizable 2×2).** -/
theorem c_sym_2_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (4 * 3) (fl 4 (kron K (s2 K A) (s3 K B)))
      = LibTriCoefAll.esym K (4 * 3) k (LibRSDiag.γ K 4 (LibCharSymDiag.g2 K α) (LibCharSymDiag.g3 K β)) :=
  LibCharKronDiag.c_kron_diag K 2 3 k (s2 K A) (s2 K P) (s2 K Q) (s3 K B) (s3 K P') (s3 K Q') (LibCharSymDiag.g2 K α) (LibCharSymDiag.g3 K β)
    (LibCharS22Diag.s2_pq K P Q hPQ) (s3_pq K P' Q' hPQ') (s2_D K P A Q α hD) (s3_D K P' B Q' β hD')

/-- **Sym^3A ⊗ Sym^1B (each a diagonalizable 2×2).** -/
theorem c_sym_3_1 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (2 * 4) (fl 2 (kron K (s3 K A) B))
      = LibTriCoefAll.esym K (2 * 4) k (LibRSDiag.γ K 2 (LibCharSymDiag.g3 K α) β) :=
  LibCharKronDiag.c_kron_diag K 3 1 k (s3 K A) (s3 K P) (s3 K Q) B P' Q' (LibCharSymDiag.g3 K α) β
    (s3_pq K P Q hPQ) hPQ' (s3_D K P A Q α hD) hD'

/-- **Sym^3A ⊗ Sym^2B (each a diagonalizable 2×2).** -/
theorem c_sym_3_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (3 * 4) (fl 3 (kron K (s3 K A) (s2 K B)))
      = LibTriCoefAll.esym K (3 * 4) k (LibRSDiag.γ K 3 (LibCharSymDiag.g3 K α) (LibCharSymDiag.g2 K β)) :=
  LibCharKronDiag.c_kron_diag K 3 2 k (s3 K A) (s3 K P) (s3 K Q) (s2 K B) (s2 K P') (s2 K Q') (LibCharSymDiag.g3 K α) (LibCharSymDiag.g2 K β)
    (s3_pq K P Q hPQ) (LibCharS22Diag.s2_pq K P' Q' hPQ') (s3_D K P A Q α hD) (s2_D K P' B Q' β hD')

/-- **Sym^3A ⊗ Sym^3B (each a diagonalizable 2×2).** -/
theorem c_sym_3_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R) (α β : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hD' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' i j = LibCircDet.dg K β i j) :
    LibCharPolyC.c K k (4 * 4) (fl 4 (kron K (s3 K A) (s3 K B)))
      = LibTriCoefAll.esym K (4 * 4) k (LibRSDiag.γ K 4 (LibCharSymDiag.g3 K α) (LibCharSymDiag.g3 K β)) :=
  LibCharKronDiag.c_kron_diag K 3 3 k (s3 K A) (s3 K P) (s3 K Q) (s3 K B) (s3 K P') (s3 K Q') (LibCharSymDiag.g3 K α) (LibCharSymDiag.g3 K β)
    (s3_pq K P Q hPQ) (s3_pq K P' Q' hPQ') (s3_D K P A Q α hD) (s3_D K P' B Q' β hD')

end LibCharSymKron

#print axioms LibCharSymKron.s3_dg
#print axioms LibCharSymKron.c_sym_1_3
#print axioms LibCharSymKron.c_sym_3_3

#print axioms LibCharSymKron.s3_pq
#print axioms LibCharSymKron.s3_conj4
#print axioms LibCharSymKron.s2_D
#print axioms LibCharSymKron.s3_D
#print axioms LibCharSymKron.c_sym_1_2
#print axioms LibCharSymKron.c_sym_2_1
#print axioms LibCharSymKron.c_sym_2_2
#print axioms LibCharSymKron.c_sym_2_3
#print axioms LibCharSymKron.c_sym_3_1
#print axioms LibCharSymKron.c_sym_3_2
