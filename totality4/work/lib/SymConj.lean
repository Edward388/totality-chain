/-
  lib/SymConj.lean — T46 shared library, cycle 491 (G151a): identity and similarity for symmetric powers.

  Any commutative ring, P, Q, A 2×2, PQ = I (i, j < 2):
    s2_id / s3_id     Sym²(I) = I, Sym³(I) = I                       (entrywise)
    s2_conj_det       det(I − x Sym²(PAQ)) = det(I − x Sym²A)
    s3_conj_det       det(I − x Sym³(PAQ)) = det(I − x Sym³A)
  (Via Sym2.s2_mul / Sym3Mul.s3_mul: Sym^k(PAQ) = Sym^kP·Sym^kA·Sym^kQ, Sym^kP·Sym^kQ = Sym^k(PQ) = I, SimInv.det_sim.)
  Lean 4 core only, no axioms.
-/
import lib.GL2SymSeries

namespace LibSymConj
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibSym2 LibSym3

variable {R : Type} (K : CRing R)

theorem s2_id (i j : Nat) (hi : i < 3) (hj : j < 3) : s2 K (idM K) i j = idM K i j := by
  rcases three i hi with rfl | rfl | rfl <;> rcases three j hj with rfl | rfl | rfl
  · show (K.mul K.one K.one) = K.one
    lib_ring
  · show (K.mul K.one K.zero) = K.zero
    lib_ring
  · show (K.mul K.zero K.zero) = K.zero
    lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul K.one K.zero)) = K.zero
    lib_ring
  · show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one
    lib_ring
  · show (K.mul (K.add K.one K.one) (K.mul K.zero K.one)) = K.zero
    lib_ring
  · show (K.mul K.zero K.zero) = K.zero
    lib_ring
  · show (K.mul K.zero K.one) = K.zero
    lib_ring
  · show (K.mul K.one K.one) = K.one
    lib_ring

theorem s3_id (i j : Nat) (hi : i < 4) (hj : j < 4) : s3 K (idM K) i j = idM K i j := by
  rcases LibSym3Mul.four i hi with rfl | rfl | rfl | rfl <;> rcases LibSym3Mul.four j hj with rfl | rfl | rfl | rfl
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul (K.mul K.one K.one) K.one)) (K.mul K.one K.one))) = K.one
    lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one (K.mul K.one K.one)) (K.mul K.one K.zero))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul K.one (K.mul K.zero K.zero)))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul K.one (K.mul (K.mul K.zero K.zero) K.zero)))) = K.zero
    lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.zero (K.mul K.one K.one)) (K.mul K.one K.one))) = K.zero
    lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one (K.mul K.one K.one)) (K.mul K.one K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero)))) = K.one
    lib_ring
  · show (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul K.one K.one) (K.mul K.one K.zero))) (K.mul K.one (K.mul (K.mul K.zero K.one) (K.mul K.one (K.mul K.zero K.zero))))) = K.zero
    lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul K.one (K.mul K.zero K.zero)))) = K.zero
    lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul (K.mul K.zero K.zero) K.one) (K.mul K.one K.one))) = K.zero
    lib_ring
  · show (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul K.zero K.one) (K.mul K.one K.one))) (K.mul K.one (K.mul (K.mul (K.mul K.zero K.zero) K.one) (K.mul K.one K.zero)))) = K.zero
    lib_ring
  · show (K.add (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one))) (K.mul (K.add K.one K.one) (K.mul (K.mul K.zero K.one) (K.mul K.one K.zero)))) = K.one
    lib_ring
  · show (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.zero))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul (K.mul K.zero K.zero) K.zero) K.one) (K.mul K.one K.one))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul (K.mul K.zero K.zero) K.one) (K.mul K.one K.one))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul K.zero K.one) (K.mul (K.mul K.one K.one) K.one))) = K.zero
    lib_ring
  · show (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul K.one K.one) K.one) K.one))) = K.one
    lib_ring

variable (P Q A : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)

include hPQ in
theorem s2_conj_det (x : R) :
    det K 3 (imx K (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) x) = det K 3 (imx K (s2 K A) x) := by
  have h1 : ∀ i j, i < 3 → j < 3 → mmul (toSemi K) 3 (s2 K P) (s2 K Q) i j = idM K i j := by
    intro i j hi hj
    rw [← s2_mul K P Q i j hi hj, s2_congr K _ (idM K) (fun a b ha hb => hPQ a b ha hb), s2_id K i j hi hj]
  rw [← LibSimInv.det_sim K 3 (s2 K P) (s2 K A) (s2 K Q) x h1]
  apply det_ext K 3; intro i j hi hj
  show K.add (idM K i j) (K.neg (K.mul x (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j)))
    = K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j)))
  have e : s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j
      = mmul (toSemi K) 3 (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j :=
    (s2_mul K (mmul (toSemi K) 2 P A) Q i j hi hj).trans
      (LibAdj.mmul_congr_l K 3 _ (mmul (toSemi K) 3 (s2 K P) (s2 K A)) (s2 K Q) i j (fun l hl => s2_mul K P A i l hi hl))
  rw [e]

include hPQ in
theorem s3_conj_det (x : R) :
    det K 4 (imx K (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) x) = det K 4 (imx K (s3 K A) x) := by
  have h1 : ∀ i j, i < 4 → j < 4 → mmul (toSemi K) 4 (s3 K P) (s3 K Q) i j = idM K i j := by
    intro i j hi hj
    rw [← LibSym3Mul.s3_mul K P Q i j hi hj, LibSym3Mul.s3_congr K _ (idM K) (fun a b ha hb => hPQ a b ha hb), s3_id K i j hi hj]
  rw [← LibSimInv.det_sim K 4 (s3 K P) (s3 K A) (s3 K Q) x h1]
  apply det_ext K 4; intro i j hi hj
  show K.add (idM K i j) (K.neg (K.mul x (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j)))
    = K.add (idM K i j) (K.neg (K.mul x (mmul (toSemi K) 4 (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j)))
  have e : s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i j
      = mmul (toSemi K) 4 (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j :=
    (LibSym3Mul.s3_mul K (mmul (toSemi K) 2 P A) Q i j hi hj).trans
      (LibAdj.mmul_congr_l K 4 _ (mmul (toSemi K) 4 (s3 K P) (s3 K A)) (s3 K Q) i j (fun l hl => LibSym3Mul.s3_mul K P A i l hi hl))
  rw [e]

end LibSymConj

#print axioms LibSymConj.s2_id
#print axioms LibSymConj.s3_id
#print axioms LibSymConj.s2_conj_det
#print axioms LibSymConj.s3_conj_det
