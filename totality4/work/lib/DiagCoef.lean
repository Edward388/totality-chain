/-
  lib/DiagCoef.lean — T46 shared library, cycle 639 (G427, G429): local-factor coefficients of a diagonal matrix = elementary symmetric polynomials; transpose invariance.

  Any commutative ring, dg α = diag(α₀, …), es α k n = k-th elementary symmetric polynomial of α₀…α_{n−1} (recursion on the first element):
    c_ext1…4    equal entries within range ⇒ equal c_k (k ≤ 4)
    dg_split    diag(α) ≅ (α₀) ⊕ diag(α ∘ succ)   (within range)
    c_dg1…4     c_k(diag α) = e_k(α)  (k ≤ 4)       (elementary symmetric polynomials of the Satake parameters)
    c_tp1…3     c_k(Mᵀ) = c_k(M) (k ≤ 3, any n),  c4_tp4  4×4: c₄(Mᵀ) = c₄(M)
  Lean 4 core only, no axioms.
-/
import lib.AdjDual

namespace LibDiagCoef
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharQuad LibCharPolyC LibCircDet LibCharLin

variable {R : Type} (K : CRing R)

def es : (Nat → R) → Nat → Nat → R
  | _, 0, _ => K.one
  | _, _ + 1, 0 => K.zero
  | α, k + 1, n + 1 => K.add (es (fun i => α (i + 1)) (k + 1) n) (K.mul (α 0) (es (fun i => α (i + 1)) k n))

theorem c_ext1 (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) : c K 1 n M = c K 1 n M' := by
  rw [c1, c1]; exact LibE2Dsum.tr_ext K n M M' h
theorem c_ext2 (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) : c K 2 n M = c K 2 n M' := by
  rw [c2, c2]; exact LibE2Dsum.e2_ext K n M M' h
theorem c_ext3 (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) : c K 3 n M = c K 3 n M' := by
  rw [LibE3Rec.c3_e3, LibE3Rec.c3_e3]; exact LibE3Dsum.e3_ext K n M M' h
theorem c_ext4 (n : Nat) (M M' : Nat → Nat → R) (h : ∀ i j, i < n → j < n → M i j = M' i j) : c K 4 n M = c K 4 n M' := by
  rw [LibE4Rec.c4_e4, LibE4Rec.c4_e4]; exact LibE4Dsum.e4_ext K n M M' h

def one1 (a : R) : Nat → Nat → R := fun _ _ => a

theorem dg_split (α : Nat → R) (i j : Nat) : dg K α i j = dsum K (one1 (α 0)) (dg K (fun t => α (t + 1))) 1 i j := by
  cases i with
  | zero =>
    cases j with
    | zero => show K.mul (α 0) (idM K 0 0) = α 0; show K.mul (α 0) K.one = α 0; lib_ring
    | succ j' => show K.mul (α (j' + 1)) (idM K 0 (j' + 1)) = K.zero; rw [idM_zero_succ]; generalize α (j' + 1) = a; lib_ring
  | succ i' =>
    cases j with
    | zero => show K.mul (α 0) (idM K (i' + 1) 0) = K.zero; rw [idM_succ_zero]; generalize α 0 = a; lib_ring
    | succ j' => show K.mul (α (j' + 1)) (idM K (i' + 1) (j' + 1)) = K.mul (α (j' + 1)) (idM K i' j'); rw [idM_succ]

theorem es_zero (α : Nat → R) (n : Nat) : es K α 0 n = K.one := by cases n <;> rfl

theorem c1_one (a : R) : c K 1 1 (one1 a) = a := by rw [c1]; show K.add a K.zero = a; lib_ring

/-- **c₁(diag α) = e₁(α).** -/
theorem c_dg1 : ∀ (n : Nat) (α : Nat → R), c K 1 n (dg K α) = es K α 1 n
  | 0, _ => LibCoefMult.c_vanish K 0 _ 1 (Nat.succ_pos 0)
  | n + 1, α => by
    rw [show c K 1 (n + 1) (dg K α) = c K 1 (1 + n) (dg K α) by rw [Nat.add_comm n 1], c_ext1 K (1 + n) _ _ (fun i j _ _ => dg_split K α i j),
      LibCoefMult.c_dsum1, c1_one, c_dg1 n]
    show _ = K.add (es K (fun i => α (i + 1)) 1 n) (K.mul (α 0) (es K (fun i => α (i + 1)) 0 n))
    rw [es_zero]
    generalize es K (fun i => α (i + 1)) 1 n = e; generalize α 0 = a; lib_ring

theorem c_dg2 : ∀ (n : Nat) (α : Nat → R), c K 2 n (dg K α) = es K α 2 n
  | 0, _ => LibCoefMult.c_vanish K 0 _ 2 (Nat.succ_pos 1)
  | n + 1, α => by
    rw [show c K 2 (n + 1) (dg K α) = c K 2 (1 + n) (dg K α) by rw [Nat.add_comm n 1], c_ext2 K (1 + n) _ _ (fun i j _ _ => dg_split K α i j),
      LibCoefMult.c_dsum2, c1_one, c_dg2 n, c_dg1 K n, LibCoefMult.c_vanish K 1 _ 2 (Nat.lt_succ_self 1)]
    show _ = K.add (es K (fun i => α (i + 1)) 2 n) (K.mul (α 0) (es K (fun i => α (i + 1)) 1 n))
    generalize es K (fun i => α (i + 1)) 2 n = e2; generalize es K (fun i => α (i + 1)) 1 n = e1; generalize α 0 = a; lib_ring

theorem c_dg3 : ∀ (n : Nat) (α : Nat → R), c K 3 n (dg K α) = es K α 3 n
  | 0, _ => LibCoefMult.c_vanish K 0 _ 3 (Nat.succ_pos 2)
  | n + 1, α => by
    rw [show c K 3 (n + 1) (dg K α) = c K 3 (1 + n) (dg K α) by rw [Nat.add_comm n 1], c_ext3 K (1 + n) _ _ (fun i j _ _ => dg_split K α i j),
      LibCoefMult.c_dsum3, c1_one, c_dg3 n, c_dg2 K n, c_dg1 K n, LibCoefMult.c_vanish K 1 _ 2 (Nat.lt_succ_self 1),
      LibCoefMult.c_vanish K 1 _ 3 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))]
    show _ = K.add (es K (fun i => α (i + 1)) 3 n) (K.mul (α 0) (es K (fun i => α (i + 1)) 2 n))
    generalize es K (fun i => α (i + 1)) 3 n = e3; generalize es K (fun i => α (i + 1)) 2 n = e2
    generalize es K (fun i => α (i + 1)) 1 n = e1; generalize α 0 = a; lib_ring

theorem c_dg4 : ∀ (n : Nat) (α : Nat → R), c K 4 n (dg K α) = es K α 4 n
  | 0, _ => LibCoefMult.c_vanish K 0 _ 4 (Nat.succ_pos 3)
  | n + 1, α => by
    rw [show c K 4 (n + 1) (dg K α) = c K 4 (1 + n) (dg K α) by rw [Nat.add_comm n 1], c_ext4 K (1 + n) _ _ (fun i j _ _ => dg_split K α i j),
      LibCoefMult.c_dsum4, c1_one, c_dg4 n, c_dg3 K n, c_dg2 K n, c_dg1 K n, LibCoefMult.c_vanish K 1 _ 2 (by decide),
      LibCoefMult.c_vanish K 1 _ 3 (by decide), LibCoefMult.c_vanish K 1 _ 4 (by decide)]
    show _ = K.add (es K (fun i => α (i + 1)) 4 n) (K.mul (α 0) (es K (fun i => α (i + 1)) 3 n))
    generalize es K (fun i => α (i + 1)) 4 n = e4; generalize es K (fun i => α (i + 1)) 3 n = e3
    generalize es K (fun i => α (i + 1)) 2 n = e2; generalize es K (fun i => α (i + 1)) 1 n = e1; generalize α 0 = a; lib_ring

theorem c_tp1 (n : Nat) (M : Nat → Nat → R) : c K 1 n (LibScaleTp.tp M) = c K 1 n M := by rw [c1, c1]; rfl
theorem c_tp2 (n : Nat) (M : Nat → Nat → R) : c K 2 n (LibScaleTp.tp M) = c K 2 n M := by rw [c2, c2, LibScaleTp.e2_tp]
theorem c_tp3 (n : Nat) (M : Nat → Nat → R) : c K 3 n (LibScaleTp.tp M) = c K 3 n M := by
  rw [LibE3Rec.c3_e3, LibE3Rec.c3_e3, LibScaleTp.e3_tp]
theorem c4_tp4 (M : Nat → Nat → R) : c K 4 4 (LibScaleTp.tp M) = c K 4 4 M := by
  rw [cn, cn]; exact LibDetCol.tr K M 4

end LibDiagCoef

#print axioms LibDiagCoef.c_dg4
#print axioms LibDiagCoef.c_tp3
#print axioms LibDiagCoef.c4_tp4


#print axioms LibDiagCoef.c_ext1
#print axioms LibDiagCoef.c_ext2
#print axioms LibDiagCoef.c_ext3
#print axioms LibDiagCoef.c_ext4
#print axioms LibDiagCoef.dg_split
#print axioms LibDiagCoef.es_zero
#print axioms LibDiagCoef.c1_one
#print axioms LibDiagCoef.c_dg1
#print axioms LibDiagCoef.c_dg2
#print axioms LibDiagCoef.c_dg3
#print axioms LibDiagCoef.c_tp1
#print axioms LibDiagCoef.c_tp2
