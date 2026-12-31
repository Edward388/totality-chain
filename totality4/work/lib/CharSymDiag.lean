/-
  lib/CharSymDiag.lean — T46 shared library, cycle 747 (G648, G649): Sym²·Sym³ coefficients of a diagonalizable 2×2.

    g2 α = (α₀², α₀α₁, α₁²),  g3 α = (α₀³, α₀²α₁, α₀α₁², α₁³)
    s2_congr_lt, s3_congr_lt    equal 2×2 entries ⇒ equal Sym entries
    c_s2_diag    PQ = I, PAQ = dg α ⇒ c_k(Sym²A) = e_k(g2 α)
    c_s3_diag    PQ = I, PAQ = dg α ⇒ c_k(Sym³A) = e_k(g3 α)   (any k)
  Lean 4 core only, no axioms.
-/
import lib.CharPowDiag
import lib.Sym3Mul

namespace LibCharSymDiag
open DetChain LibRing LibSum LibDet LibMat LibSym2 LibSym3

variable {R : Type} (K : CRing R)

def g2 (α : Nat → R) : Nat → R
  | 0 => (K.mul (α 0) (α 0))
  | 1 => (K.mul (α 0) (α 1))
  | _ => (K.mul (α 1) (α 1))

def g3 (α : Nat → R) : Nat → R
  | 0 => (K.mul (K.mul (α 0) (α 0)) (α 0))
  | 1 => (K.mul (K.mul (α 0) (α 0)) (α 1))
  | 2 => (K.mul (K.mul (α 0) (α 1)) (α 1))
  | _ => (K.mul (K.mul (α 1) (α 1)) (α 1))

theorem s2_congr_lt (M N : Nat → Nat → R) (h : ∀ a b, a < 2 → b < 2 → M a b = N a b) (i j : Nat) :
    s2 K M i j = s2 K N i j := by
  unfold s2; rw [h 0 0 (by decide : 0 < 2) (by decide : 0 < 2), h 0 1 (by decide : 0 < 2) (by decide : 1 < 2), h 1 0 (by decide : 1 < 2) (by decide : 0 < 2), h 1 1 (by decide : 1 < 2) (by decide : 1 < 2)]

theorem s3_congr_lt (M N : Nat → Nat → R) (h : ∀ a b, a < 2 → b < 2 → M a b = N a b) (i j : Nat) :
    s3 K M i j = s3 K N i j := by
  unfold s3; rw [h 0 0 (by decide : 0 < 2) (by decide : 0 < 2), h 0 1 (by decide : 0 < 2) (by decide : 1 < 2), h 1 0 (by decide : 1 < 2) (by decide : 0 < 2), h 1 1 (by decide : 1 < 2) (by decide : 1 < 2)]

theorem c_s2_diag (k : Nat) (A P Q : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k 3 (s2 K A) = LibTriCoefAll.esym K 3 k (g2 K α) := by
  rw [← LibCharSymConj.c_s2_sim K k P Q A hPQ, ← LibCharKronDiag.c_cdg K k 3 (g2 K α)]
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  rw [s2_congr_lt K _ (LibCircDet.dg K α) hD i j]
  rcases LibSym2.three i hi with rfl | rfl | rfl <;> rcases LibSym2.three j hj with rfl | rfl | rfl
  · show (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.one)) = (K.mul (K.mul (α 0) (α 0)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.one) (K.mul (α 1) K.zero)) = (K.mul (K.mul (α 0) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.zero)) = (K.mul (K.mul (α 1) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.mul (α 0) K.one) (K.mul (α 0) K.zero))) = (K.mul (K.mul (α 0) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.add (K.mul (K.mul (α 0) K.one) (K.mul (α 1) K.one)) (K.mul (K.mul (α 1) K.zero) (K.mul (α 0) K.zero))) = (K.mul (K.mul (α 0) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul (K.mul (α 1) K.zero) (K.mul (α 1) K.one))) = (K.mul (K.mul (α 1) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.zero) (K.mul (α 0) K.zero)) = (K.mul (K.mul (α 0) (α 0)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 0) K.zero) (K.mul (α 1) K.one)) = (K.mul (K.mul (α 0) (α 1)) K.zero)
    generalize α 0 = a; generalize α 1 = b; lib_ring
  · show (K.mul (K.mul (α 1) K.one) (K.mul (α 1) K.one)) = (K.mul (K.mul (α 1) (α 1)) K.one)
    generalize α 0 = a; generalize α 1 = b; lib_ring

theorem c_s3_diag (k : Nat) (A P Q : Nat → Nat → R) (α : Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hD : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q i j = LibCircDet.dg K α i j) :
    LibCharPolyC.c K k 4 (s3 K A) = LibTriCoefAll.esym K 4 k (g3 K α) := by
  rw [← LibCharSymConj.c_s3_sim K k P Q A hPQ, ← LibCharKronDiag.c_cdg K k 4 (g3 K α)]
  apply LibCharDiagz.c_ext_all; intro i j hi hj
  rw [s3_congr_lt K _ (LibCircDet.dg K α) hD i j]
  rcases LibSym3Mul.four i hi with rfl | rfl | rfl | rfl <;> rcases LibSym3Mul.four j hj with rfl | rfl | rfl | rfl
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

end LibCharSymDiag

#print axioms LibCharSymDiag.c_s2_diag
#print axioms LibCharSymDiag.c_s3_diag

#print axioms LibCharSymDiag.s2_congr_lt
#print axioms LibCharSymDiag.s3_congr_lt
