/-
  lib/S4Det.lean — T46 shared library, cycle 561 (G254): determinant relation for Sym⁴A (S4).

  Any commutative ring, A any 2×2, d = det A:
    det_sym22_blocks   det(Sym²A⊗Sym²A) = d² · det(d·Sym²A) · det(S4 A)        (P, Q of Sym22: det_conj_gen + DetBlock twice)
    s4_det_rel         d² · d⁶ · det(S4 A) = d¹⁸                                (KronDetGen.det_kron + Sym2Det.det_s2)
  (If d is not a zero divisor then det S4 A = d¹⁰.)
  Lean 4 core only, no axioms.
-/
import lib.A4Gen

namespace LibS4Det
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym22

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

/-- **det(Sym²A⊗Sym²A) = d² · det(d·Sym²A) · det(S4 A).** -/
theorem det_sym22_blocks :
    det K (3 * 3) (fl 3 (kron K (s2 K A) (s2 K A)))
      = K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
          (det K 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j))))
          (det K 5 (S4 K A)) := by
  show det K 9 (M9 K A) = _
  rw [← LibDiagLocalGen.det_conj_gen K 9 (M9 K A) (Pm9 K) (Qm9 K) (pq9 K)]
  show det K (1 + 8) (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) = _
  refine Eq.trans (LibDetBlock.det_block K 8 1 (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)) (low1 K A)) ?_
  show K.mul (det K 1 (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K)))
    (det K (3 + 5) (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j))) = _
  rw [LibDetBlock.det_block K 5 3 _ (low2 K A), LibDet.det_one K (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) i j)]
  show K.mul (mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) 0 0) _ = _
  rw [c00 K A]
  have e2 : det K 3 (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j))
      = det K 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j)) :=
    det_ext K 3 _ _ (fun i j hi hj => mid K A i j hi hj)
  have e3 : det K 5 (fun i j => (fun i j => mmul (toSemi K) 9 (mmul (toSemi K) 9 (Pm9 K) (M9 K A)) (Qm9 K) (1 + i) (1 + j)) (3 + i) (3 + j))
      = det K 5 (S4 K A) :=
    det_ext K 5 _ _ (fun i j hi hj => last K A i j hi hj)
  rw [e2, e3]
  generalize det K 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j)) = U
  generalize det K 5 (S4 K A) = W
  lib_ring

/-- **d² · det(d·Sym²A) · det(S4 A) = (det Sym²A)³ (det Sym²A)³.** -/
theorem s4_det_rel :
    K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))
        (det K 3 (fun i j => K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (s2 K A i j))))
        (det K 5 (S4 K A))
      = K.mul (pw K (det K 3 (s2 K A)) 3) (pw K (det K 3 (s2 K A)) 3) :=
  (det_sym22_blocks K A).symm.trans (det_kron K (s2 K A) (s2 K A) 2 2)

end LibS4Det

#print axioms LibS4Det.det_sym22_blocks
#print axioms LibS4Det.s4_det_rel
