/-
  lib/CGGen2.lean — T46 shared library, cycle 547 (G238–G241): general Clebsch–Gordan — any 2×2, any commutative ring (G142).

  M = fl(A ⊗ Sym²A) (6×6). The kernel (≅ V⊗det) of the multiplication map V⊗Sym²V → Sym³V is spanned by e₁ − e₃, e₂ − e₄ (found by script).
  Q = [e₁ − e₃, e₂ − e₄, e₀, e₃, e₄, e₅], P = Q⁻¹ (integral, unimodular):
    pq / qp        PQ = QP = I                                          (G238)
    conj_low       (PMQ)_{ij} = 0  (2 ≤ i < 6, j < 2)                   (G239: block upper triangular)
    conj_tl        (PMQ)_{ij} = det A · A_ij  (i, j < 2)                (G240)
    conj_br        (PMQ)_{2+i, 2+j} = (Sym³A)_ij  (i, j < 4)            (G240)
    cg_gen         det(I − x(A⊗Sym²A)) = det(I − x Sym³A) · det(I − x det A · A)   (G241)
  I.e. L(π ⊗ Sym²π) = L(Sym³π) L(π ⊗ ω) with no diagonalizability/triangularity hypothesis and no inverse of 3 (integral change of basis).
  (SimInv.det_sim + BlockEuler; entries expanded by script, then lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.TriSymRS

namespace LibCGGen2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem six (i : Nat) (hi : i < 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i => cases i with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ i => cases i with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ i => cases i with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | succ i => cases i with
            | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            | succ i => exact absurd hi (Nat.not_lt_of_le (Nat.le_add_left 6 i))

def Pm : Nat → Nat → R := fun i j =>
  (cond (Nat.beq i 0) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.one (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 1) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.one (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 2) (cond (Nat.beq j 0) K.one (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 3) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.one (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.one (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 4) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.one (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.one K.zero))))) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.one))))))))))

def Qm : Nat → Nat → R := fun i j =>
  (cond (Nat.beq i 0) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.one (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 1) (cond (Nat.beq j 0) K.one (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 2) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.one (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 3) (cond (Nat.beq j 0) (K.neg K.one) (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.one (cond (Nat.beq j 4) K.zero K.zero))))) (cond (Nat.beq i 4) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) (K.neg K.one) (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.one K.zero))))) (cond (Nat.beq j 0) K.zero (cond (Nat.beq j 1) K.zero (cond (Nat.beq j 2) K.zero (cond (Nat.beq j 3) K.zero (cond (Nat.beq j 4) K.zero K.one))))))))))

def M6 : Nat → Nat → R := fl 3 (kron K A (s2 K A))

theorem pq00 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 0 = idM K 0 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem pq01 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 1 = idM K 0 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq02 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 2 = idM K 0 2 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq03 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 3 = idM K 0 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq04 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 4 = idM K 0 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq05 : mmul (toSemi K) 6 (Pm K) (Qm K) 0 5 = idM K 0 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem pq10 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq11 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem pq12 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq13 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq14 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq15 : mmul (toSemi K) 6 (Pm K) (Qm K) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem pq20 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq21 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq22 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem pq23 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq24 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq25 : mmul (toSemi K) 6 (Pm K) (Qm K) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem pq30 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 0 = idM K 3 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq31 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 1 = idM K 3 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq32 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 2 = idM K 3 2 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq33 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 3 = idM K 3 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem pq34 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 4 = idM K 3 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq35 : mmul (toSemi K) 6 (Pm K) (Qm K) 3 5 = idM K 3 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem pq40 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 0 = idM K 4 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq41 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 1 = idM K 4 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one (K.neg K.one)) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq42 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 2 = idM K 4 2 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq43 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 3 = idM K 4 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq44 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 4 = idM K 4 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem pq45 : mmul (toSemi K) 6 (Pm K) (Qm K) 4 5 = idM K 4 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem pq50 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 0 = idM K 5 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq51 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 1 = idM K 5 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq52 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 2 = idM K 5 2 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq53 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 3 = idM K 5 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq54 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 4 = idM K 5 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem pq55 : mmul (toSemi K) 6 (Pm K) (Qm K) 5 5 = idM K 5 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) K.zero)))))) = K.one; lib_ring

theorem pq (i j : Nat) (hi : i < 6) (hj : j < 6) : mmul (toSemi K) 6 (Pm K) (Qm K) i j = idM K i j := by
  rcases six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pq00 K
  · exact pq01 K
  · exact pq02 K
  · exact pq03 K
  · exact pq04 K
  · exact pq05 K
  · exact pq10 K
  · exact pq11 K
  · exact pq12 K
  · exact pq13 K
  · exact pq14 K
  · exact pq15 K
  · exact pq20 K
  · exact pq21 K
  · exact pq22 K
  · exact pq23 K
  · exact pq24 K
  · exact pq25 K
  · exact pq30 K
  · exact pq31 K
  · exact pq32 K
  · exact pq33 K
  · exact pq34 K
  · exact pq35 K
  · exact pq40 K
  · exact pq41 K
  · exact pq42 K
  · exact pq43 K
  · exact pq44 K
  · exact pq45 K
  · exact pq50 K
  · exact pq51 K
  · exact pq52 K
  · exact pq53 K
  · exact pq54 K
  · exact pq55 K

theorem qp00 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 0 = idM K 0 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem qp01 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 1 = idM K 0 1 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp02 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 2 = idM K 0 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp03 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 3 = idM K 0 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp04 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 4 = idM K 0 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp05 : mmul (toSemi K) 6 (Qm K) (Pm K) 0 5 = idM K 0 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem qp10 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp11 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem qp12 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp13 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp14 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp15 : mmul (toSemi K) 6 (Qm K) (Pm K) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem qp20 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp21 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp22 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem qp23 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp24 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp25 : mmul (toSemi K) 6 (Qm K) (Pm K) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem qp30 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 0 = idM K 3 0 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp31 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 1 = idM K 3 1 := by
  show (K.add (K.mul (K.neg K.one) K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp32 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 2 = idM K 3 2 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp33 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 3 = idM K 3 3 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem qp34 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 4 = idM K 3 4 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp35 : mmul (toSemi K) 6 (Qm K) (Pm K) 3 5 = idM K 3 5 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem qp40 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 0 = idM K 4 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp41 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 1 = idM K 4 1 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp42 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 2 = idM K 4 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp43 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 3 = idM K 4 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp44 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 4 = idM K 4 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero)))))) = K.one; lib_ring

theorem qp45 : mmul (toSemi K) 6 (Qm K) (Pm K) 4 5 = idM K 4 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) K.zero)))))) = K.zero; lib_ring

theorem qp50 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 0 = idM K 5 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp51 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 1 = idM K 5 1 := by
  show (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp52 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 2 = idM K 5 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp53 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 3 = idM K 5 3 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp54 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 4 = idM K 5 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero)))))) = K.zero; lib_ring

theorem qp55 : mmul (toSemi K) 6 (Qm K) (Pm K) 5 5 = idM K 5 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) K.zero)))))) = K.one; lib_ring

theorem qp (i j : Nat) (hi : i < 6) (hj : j < 6) : mmul (toSemi K) 6 (Qm K) (Pm K) i j = idM K i j := by
  rcases six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact qp00 K
  · exact qp01 K
  · exact qp02 K
  · exact qp03 K
  · exact qp04 K
  · exact qp05 K
  · exact qp10 K
  · exact qp11 K
  · exact qp12 K
  · exact qp13 K
  · exact qp14 K
  · exact qp15 K
  · exact qp20 K
  · exact qp21 K
  · exact qp22 K
  · exact qp23 K
  · exact qp24 K
  · exact qp25 K
  · exact qp30 K
  · exact qp31 K
  · exact qp32 K
  · exact qp33 K
  · exact qp34 K
  · exact qp35 K
  · exact qp40 K
  · exact qp41 K
  · exact qp42 K
  · exact qp43 K
  · exact qp44 K
  · exact qp45 K
  · exact qp50 K
  · exact qp51 K
  · exact qp52 K
  · exact qp53 K
  · exact qp54 K
  · exact qp55 K

theorem low20 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 0 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low21 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 1 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low30 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 0 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low31 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 1 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low40 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 0 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low41 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 1 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low50 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 0 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem low51 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 1 = K.zero := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.zero; lib_ring

theorem tl00 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 0 0 = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 0 0) := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 0 0); lib_ring

theorem tl01 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 0 1 = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 0 1) := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 0 1); lib_ring

theorem tl10 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 1 0 = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 1 0) := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 1 0); lib_ring

theorem tl11 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 1 1 = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 1 1) := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) (K.neg K.one)) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A 1 1); lib_ring

theorem br00 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 2 = s3 K A 0 0 := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul (A 0 0) (A 0 0)) (A 0 0))) (K.mul K.one K.one))); lib_ring

theorem br01 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 3 = s3 K A 0 1 := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul K.one (K.mul (A 0 0) (A 0 0))) (K.mul K.one (A 0 1)))); lib_ring

theorem br02 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 4 = s3 K A 0 2 := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul K.one (A 0 0)) (K.mul K.one (K.mul (A 0 1) (A 0 1))))); lib_ring

theorem br03 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 2 5 = s3 K A 0 3 := by
  show (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) K.zero)))))) = (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul K.one (K.mul (K.mul (A 0 1) (A 0 1)) (A 0 1))))); lib_ring

theorem br10 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 2 = s3 K A 1 0 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0))) (K.mul K.one K.one))); lib_ring

theorem br11 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 3 = s3 K A 1 1 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul (A 0 0) (A 0 0))) (K.mul (A 1 1) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) (A 0 0)) (K.mul K.one (A 0 1))))); lib_ring

theorem br12 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 4 = s3 K A 1 2 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul K.one (A 0 0)) (K.mul (A 1 1) (A 0 1)))) (K.mul K.one (K.mul (K.mul (A 1 0) K.one) (K.mul K.one (K.mul (A 0 1) (A 0 1)))))); lib_ring

theorem br13 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 3 5 = s3 K A 1 3 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) K.zero)))))) = (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1))))); lib_ring

theorem br20 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 2 = s3 K A 2 0 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) (A 0 0)) (K.mul K.one K.one))); lib_ring

theorem br21 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 3 = s3 K A 2 1 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) (A 0 0)) (K.mul (A 1 1) K.one))) (K.mul K.one (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) K.one) (K.mul K.one (A 0 1))))); lib_ring

theorem br22 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 4 = s3 K A 2 2 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.add (K.mul K.one (K.mul (K.mul K.one (A 0 0)) (K.mul (K.mul (A 1 1) (A 1 1)) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul (A 1 0) K.one) (K.mul (A 1 1) (A 0 1))))); lib_ring

theorem br23 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 4 5 = s3 K A 2 3 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) K.zero)))))) = (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul (A 1 1) (A 1 1)) (A 0 1)))); lib_ring

theorem br30 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 2 = s3 K A 3 0 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) (A 1 0)) K.one) (K.mul K.one K.one))); lib_ring

theorem br31 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 3 = s3 K A 3 1 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul (K.mul (A 1 0) (A 1 0)) K.one) (K.mul (A 1 1) K.one))); lib_ring

theorem br32 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 4 = s3 K A 3 2 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.one) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) K.zero)))))) = (K.mul K.one (K.mul (K.mul (A 1 0) K.one) (K.mul (K.mul (A 1 1) (A 1 1)) K.one))); lib_ring

theorem br33 : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) 5 5 = s3 K A 3 3 := by
  show (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 0) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 0) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 0) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 0)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 0) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 0)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 0) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 0) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.add (K.mul (A 0 0) (A 1 1)) (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 0) (A 1 1)))) K.zero)))))) K.zero) (K.add (K.mul (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.zero (K.mul (A 0 1) (K.mul (A 1 1) (A 1 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (A 0 1) (A 0 1)))) (K.add (K.mul K.zero (K.mul (A 1 1) (K.mul (K.add K.one K.one) (K.mul (A 0 1) (A 1 1))))) (K.add (K.mul K.one (K.mul (A 1 1) (K.mul (A 1 1) (A 1 1)))) K.zero)))))) K.one) K.zero)))))) = (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul (A 1 1) (A 1 1)) (A 1 1)) K.one))); lib_ring

theorem conj_low (i j : Nat) (hi : 2 ≤ i) (hi' : i < 2 + 4) (hj : j < 2) : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) i j = K.zero := by
  rcases six i hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases six j (Nat.lt_trans hj (by decide)) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) | skip
  · exact low20 K A
  · exact low21 K A
  · exact low30 K A
  · exact low31 K A
  · exact low40 K A
  · exact low41 K A
  · exact low50 K A
  · exact low51 K A

theorem conj_tl (i j : Nat) (hi : i < 2) (hj : j < 2) : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) i j = K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j) := by
  rcases LibSym2.three i (Nat.lt_trans hi (by decide)) with rfl | rfl | rfl <;> rcases LibSym2.three j (Nat.lt_trans hj (by decide)) with rfl | rfl | rfl <;>
    first | exact absurd hi (by decide) | exact absurd hj (by decide) | skip
  · exact tl00 K A
  · exact tl01 K A
  · exact tl10 K A
  · exact tl11 K A

theorem conj_br (i j : Nat) (hi : i < 4) (hj : j < 4) : mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) (2 + i) (2 + j) = s3 K A i j := by
  rcases LibSym3Tri.four i hi with rfl | rfl | rfl | rfl <;> rcases LibSym3Tri.four j hj with rfl | rfl | rfl | rfl
  · exact br00 K A
  · exact br01 K A
  · exact br02 K A
  · exact br03 K A
  · exact br10 K A
  · exact br11 K A
  · exact br12 K A
  · exact br13 K A
  · exact br20 K A
  · exact br21 K A
  · exact br22 K A
  · exact br23 K A
  · exact br30 K A
  · exact br31 K A
  · exact br32 K A
  · exact br33 K A

/-- **L(A ⊗ Sym²A) = L(Sym³A) · L(det A · A)** (any 2×2 A, any commutative ring). -/
theorem cg_gen (x : R) :
    det K (2 * 3) (imx K (fl 3 (kron K A (s2 K A))) x)
      = K.mul (det K 4 (imx K (s3 K A) x)) (det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x)) := by
  show det K 6 (imx K (M6 K A) x) = _
  rw [← LibSimInv.det_sim K 6 (Pm K) (M6 K A) (Qm K) x (pq K)]
  show det K (2 + 4) (imx K (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) x) = _
  rw [LibBlockEuler.block_euler K 2 4 _ x (conj_low K A)]
  have e1 : det K 2 (imx K (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K)) x) = det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x) :=
    det_ext K 2 _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) i j))) = _
      rw [conj_tl K A i j hi hj]; rfl)
  have e2 : det K 4 (imx K (fun i j => mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) (2 + i) (2 + j)) x) = det K 4 (imx K (s3 K A) x) :=
    det_ext K 4 _ _ (fun i j hi hj => by
      show K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) 6 (mmul (toSemi K) 6 (Pm K) (M6 K A)) (Qm K) (2 + i) (2 + j)))) = K.add (idM K i j) (K.neg (K.mul x (s3 K A i j)))
      rw [conj_br K A i j hi hj])
  rw [e1, e2]
  generalize det K 4 (imx K (s3 K A) x) = U
  generalize det K 2 (imx K (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (A i j)) x) = W
  lib_ring

end LibCGGen2

#print axioms LibCGGen2.pq
#print axioms LibCGGen2.conj_low
#print axioms LibCGGen2.conj_tl
#print axioms LibCGGen2.conj_br
#print axioms LibCGGen2.cg_gen

#print axioms LibCGGen2.six
#print axioms LibCGGen2.pq00
#print axioms LibCGGen2.pq01
#print axioms LibCGGen2.pq02
#print axioms LibCGGen2.pq03
#print axioms LibCGGen2.pq04
#print axioms LibCGGen2.pq05
#print axioms LibCGGen2.pq10
#print axioms LibCGGen2.pq11
#print axioms LibCGGen2.pq12
#print axioms LibCGGen2.pq13
#print axioms LibCGGen2.pq14
#print axioms LibCGGen2.pq15
#print axioms LibCGGen2.pq20
#print axioms LibCGGen2.pq21
#print axioms LibCGGen2.pq22
#print axioms LibCGGen2.pq23
#print axioms LibCGGen2.pq24
#print axioms LibCGGen2.pq25
#print axioms LibCGGen2.pq30
#print axioms LibCGGen2.pq31
#print axioms LibCGGen2.pq32
#print axioms LibCGGen2.pq33
#print axioms LibCGGen2.pq34
#print axioms LibCGGen2.pq35
#print axioms LibCGGen2.pq40
#print axioms LibCGGen2.pq41
#print axioms LibCGGen2.pq42
#print axioms LibCGGen2.pq43
#print axioms LibCGGen2.pq44
#print axioms LibCGGen2.pq45
#print axioms LibCGGen2.pq50
#print axioms LibCGGen2.pq51
#print axioms LibCGGen2.pq52
#print axioms LibCGGen2.pq53
#print axioms LibCGGen2.pq54
#print axioms LibCGGen2.pq55
#print axioms LibCGGen2.qp00
#print axioms LibCGGen2.qp01
#print axioms LibCGGen2.qp02
#print axioms LibCGGen2.qp03
#print axioms LibCGGen2.qp04
#print axioms LibCGGen2.qp05
#print axioms LibCGGen2.qp10
#print axioms LibCGGen2.qp11
#print axioms LibCGGen2.qp12
#print axioms LibCGGen2.qp13
#print axioms LibCGGen2.qp14
#print axioms LibCGGen2.qp15
#print axioms LibCGGen2.qp20
#print axioms LibCGGen2.qp21
#print axioms LibCGGen2.qp22
#print axioms LibCGGen2.qp23
#print axioms LibCGGen2.qp24
#print axioms LibCGGen2.qp25
#print axioms LibCGGen2.qp30
#print axioms LibCGGen2.qp31
#print axioms LibCGGen2.qp32
#print axioms LibCGGen2.qp33
#print axioms LibCGGen2.qp34
#print axioms LibCGGen2.qp35
#print axioms LibCGGen2.qp40
#print axioms LibCGGen2.qp41
#print axioms LibCGGen2.qp42
#print axioms LibCGGen2.qp43
#print axioms LibCGGen2.qp44
#print axioms LibCGGen2.qp45
#print axioms LibCGGen2.qp50
#print axioms LibCGGen2.qp51
#print axioms LibCGGen2.qp52
#print axioms LibCGGen2.qp53
#print axioms LibCGGen2.qp54
#print axioms LibCGGen2.qp55
#print axioms LibCGGen2.qp
#print axioms LibCGGen2.low20
#print axioms LibCGGen2.low21
#print axioms LibCGGen2.low30
#print axioms LibCGGen2.low31
#print axioms LibCGGen2.low40
#print axioms LibCGGen2.low41
#print axioms LibCGGen2.low50
#print axioms LibCGGen2.low51
#print axioms LibCGGen2.tl00
#print axioms LibCGGen2.tl01
#print axioms LibCGGen2.tl10
#print axioms LibCGGen2.tl11
#print axioms LibCGGen2.br00
#print axioms LibCGGen2.br01
#print axioms LibCGGen2.br02
#print axioms LibCGGen2.br03
#print axioms LibCGGen2.br10
#print axioms LibCGGen2.br11
#print axioms LibCGGen2.br12
#print axioms LibCGGen2.br13
#print axioms LibCGGen2.br20
#print axioms LibCGGen2.br21
#print axioms LibCGGen2.br22
#print axioms LibCGGen2.br23
#print axioms LibCGGen2.br30
#print axioms LibCGGen2.br31
#print axioms LibCGGen2.br32
#print axioms LibCGGen2.br33
