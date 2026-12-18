/-
  lib/EsymTensorStd2c.lean — T46 shared library: squares and higher invariants of A ⊗ [x, y].
    sym2_two    Sym^2(A ⊗ [x, y]) ~ Sym^2 A ⊗ [x^2, xy, y^2] ⊕ xy · Lambda^2 A
    alt2_two    Lambda^2(A ⊗ [x, y]) ~ xy · Sym^2 A ⊕ Lambda^2 A ⊗ [x^2, xy, y^2]
    e3_two      e_3(A ⊗ [x, y]) = (x^3 + y^3) e_3(A) + xy (x + y) e_1(A) e_2(A)
    e3_gl2x2, e4_gl2x2   e_3([a,b] ⊗ [x,y]) = xy (x+y) (a+b) ab,  e_4 = (xy)^2 (ab)^2
    etop_two    e_(2n)(A ⊗ [x, y]) = x^n det A · y^n det A     (n = ln A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTensorStd2b
import lib.EsymSymDetTop
import lib.EsymAltKGL2

namespace LibEsymTensorStd2c
open DetChain LibRing LibNewton LibEsymProdL LibEsymSymDet LibEsymPermCG LibEsymSym2Alt2 LibEsymTensorStd2

section
variable {V : Type} (K : CRing V)

theorem single_xy (x y : V) (L : List V) : prodList K L [K.mul x y] = L.map (K.mul (K.mul x y)) := by
  rw [LibEsymGL2x2Sq.prod_single_r, LibEsymAltKGL2.map_mul_r]

theorem sym2_two (x y : V) (A : List V) : List.Perm (sym2L K (prodList K A [x, y]))
    (prodList K (sym2L K A) [K.mul x x, K.mul x y, K.mul y y] ++ (alt2L K A).map (K.mul (K.mul x y))) := by
  have h := LibEsymSq2Tensor.sym2_tensor K [x, y] A
  rw [show sym2L K [x, y] = [K.mul x x, K.mul x y, K.mul y y] from rfl,
    show alt2L K [x, y] = [K.mul x y] from rfl, single_xy] at h
  exact h

theorem alt2_two (x y : V) (A : List V) : List.Perm (alt2L K (prodList K A [x, y]))
    ((sym2L K A).map (K.mul (K.mul x y)) ++ prodList K (alt2L K A) [K.mul x x, K.mul x y, K.mul y y]) := by
  have h := LibEsymSq2Tensor.alt2_tensor K [x, y] A
  rw [show sym2L K [x, y] = [K.mul x x, K.mul x y, K.mul y y] from rfl,
    show alt2L K [x, y] = [K.mul x y] from rfl, single_xy] at h
  exact h

theorem e3_two (x y : V) (A : List V) :
    esym K (prodList K A [x, y]) 3
      = K.add (K.mul (K.add (K.mul x (K.mul x x)) (K.mul y (K.mul y y))) (esym K A 3))
          (K.mul (K.mul (K.mul x y) (K.add x y)) (K.mul (esym K A 1) (esym K A 2))) := by
  rw [esym_two]
  show K.add (K.mul (K.mul K.one (esym K A 0)) (K.mul (K.mul (K.mul (K.mul K.one y) y) y) (esym K A 3)))
      (K.add (K.mul (K.mul (K.mul K.one x) (esym K A 1)) (K.mul (K.mul (K.mul K.one y) y) (esym K A 2)))
        (K.add (K.mul (K.mul (K.mul (K.mul K.one x) x) (esym K A 2)) (K.mul (K.mul K.one y) (esym K A 1)))
          (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) x) x) (esym K A 3)) (K.mul K.one (esym K A 0))))) = _
  rw [LibEsymPsumEe.e0]
  lib_ring

theorem e3_gl2x2 (a b x y : V) :
    esym K (prodList K [a, b] [x, y]) 3 = K.mul (K.mul (K.mul x y) (K.add x y)) (K.mul (K.add a b) (K.mul a b)) := by
  have h : ∀ p q r s : V, esym K [p, q, r, s] 3
      = K.add (K.add (K.add (K.add K.zero (K.mul s K.zero)) (K.mul r (K.add K.zero (K.mul s K.zero))))
          (K.mul q (K.add (K.add K.zero (K.mul s K.zero)) (K.mul r (K.add K.zero (K.mul s K.one))))))
          (K.mul p (K.add (K.add (K.add K.zero (K.mul s K.zero)) (K.mul r (K.add K.zero (K.mul s K.one))))
            (K.mul q (K.add (K.add K.zero (K.mul s K.one)) (K.mul r K.one))))) := fun _ _ _ _ => rfl
  show esym K [K.mul a x, K.mul a y, K.mul b x, K.mul b y] 3 = _
  rw [h]
  lib_ring

theorem e4_gl2x2 (a b x y : V) :
    esym K (prodList K [a, b] [x, y]) 4 = K.mul (K.mul (K.mul x y) (K.mul x y)) (K.mul (K.mul a b) (K.mul a b)) := by
  rw [show (4 : Nat) = ln (prodList K [a, b] [x, y]) from rfl, LibEsymSymDetTop.esym_top]
  show K.mul (K.mul a x) (K.mul (K.mul a y) (K.mul (K.mul b x) (K.mul (K.mul b y) K.one))) = _
  lib_ring

theorem etop_two (x y : V) (A : List V) :
    esym K (prodList K A [x, y]) (ln A + ln A)
      = K.mul (K.mul (LibTlatUpPow.pw K x (ln A)) (prd K A)) (K.mul (LibTlatUpPow.pw K y (ln A)) (prd K A)) := by
  rw [← ln_two K x y A, LibEsymSymDetTop.esym_top, LibEsymTensorStd2b.det_two]
end

end LibEsymTensorStd2c

#print axioms LibEsymTensorStd2c.single_xy
#print axioms LibEsymTensorStd2c.sym2_two
#print axioms LibEsymTensorStd2c.alt2_two
#print axioms LibEsymTensorStd2c.e3_two
#print axioms LibEsymTensorStd2c.e3_gl2x2
#print axioms LibEsymTensorStd2c.e4_gl2x2
#print axioms LibEsymTensorStd2c.etop_two
