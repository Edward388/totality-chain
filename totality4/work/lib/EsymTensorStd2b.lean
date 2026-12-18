/-
  lib/EsymTensorStd2b.lean — T46 shared library: explicit invariants of A ⊗ [x, y].
    e2_two      e_2(A ⊗ [x, y]) = (x^2 + y^2) e_2(A) + x y e_1(A)^2
    h2_two      h_2(A ⊗ [x, y]) = (x^2 + y^2) h_2(A) + x y h_1(A)^2
    det_two     det(A ⊗ [x, y]) = x^n det(A) · y^n det(A)    (n = ln A)
    paired_two  paired c A A'  ⇒  paired (c · (x y)) (A ⊗ [x, y]) (A' ⊗ [y, x])
    fe_two      the functional equation of A ⊗ [x, y]
    pj_two      p_j(A ⊗ [x, y]) = (x^j + y^j) p_j(A)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTensorStd2
import lib.EsymAltKQBinEe

namespace LibEsymTensorStd2b
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymDet LibEsymPermCG LibEsymDual LibEsymAltKChar
  LibEsymTensorStd2 LibEsymSymPowH

section
variable {V : Type} (K : CRing V)

theorem e2_two (x y : V) (A : List V) :
    esym K (prodList K A [x, y]) 2
      = K.add (K.mul (K.add (K.mul x x) (K.mul y y)) (esym K A 2)) (K.mul (K.mul x y) (K.mul (esym K A 1) (esym K A 1))) := by
  rw [esym_two, show cv K (fun i => K.mul (LibTlatUpPow.pw K x i) (esym K A i))
      (fun j => K.mul (LibTlatUpPow.pw K y j) (esym K A j)) 2
    = K.add (K.mul (K.mul (LibTlatUpPow.pw K x 0) (esym K A 0)) (K.mul (LibTlatUpPow.pw K y 2) (esym K A 2)))
        (K.add (K.mul (K.mul (LibTlatUpPow.pw K x 1) (esym K A 1)) (K.mul (LibTlatUpPow.pw K y 1) (esym K A 1)))
          (K.mul (K.mul (LibTlatUpPow.pw K x 2) (esym K A 2)) (K.mul (LibTlatUpPow.pw K y 0) (esym K A 0)))) from rfl,
    LibEsymPsumEe.e0]
  show K.add (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul K.one y) y) (esym K A 2)))
      (K.add (K.mul (K.mul (K.mul K.one x) (esym K A 1)) (K.mul (K.mul K.one y) (esym K A 1)))
        (K.mul (K.mul (K.mul (K.mul K.one x) x) (esym K A 2)) (K.mul K.one K.one))) = _
  lib_ring

theorem h2_two (x y : V) (A : List V) :
    hh K (prodList K A [x, y]) 2
      = K.add (K.mul (K.add (K.mul x x) (K.mul y y)) (hh K A 2)) (K.mul (K.mul x y) (K.mul (hh K A 1) (hh K A 1))) := by
  rw [hh_two, show cv K (fun i => K.mul (LibTlatUpPow.pw K x i) (hh K A i))
      (fun j => K.mul (LibTlatUpPow.pw K y j) (hh K A j)) 2
    = K.add (K.mul (K.mul (LibTlatUpPow.pw K x 0) (hh K A 0)) (K.mul (LibTlatUpPow.pw K y 2) (hh K A 2)))
        (K.add (K.mul (K.mul (LibTlatUpPow.pw K x 1) (hh K A 1)) (K.mul (LibTlatUpPow.pw K y 1) (hh K A 1)))
          (K.mul (K.mul (LibTlatUpPow.pw K x 2) (hh K A 2)) (K.mul (LibTlatUpPow.pw K y 0) (hh K A 0)))) from rfl,
    hh_zero]
  show K.add (K.mul (K.mul K.one K.one) (K.mul (K.mul (K.mul K.one y) y) (hh K A 2)))
      (K.add (K.mul (K.mul (K.mul K.one x) (hh K A 1)) (K.mul (K.mul K.one y) (hh K A 1)))
        (K.mul (K.mul (K.mul (K.mul K.one x) x) (hh K A 2)) (K.mul K.one K.one))) = _
  lib_ring

theorem det_two (x y : V) (A : List V) :
    prd K (prodList K A [x, y])
      = K.mul (K.mul (LibTlatUpPow.pw K x (ln A)) (prd K A)) (K.mul (LibTlatUpPow.pw K y (ln A)) (prd K A)) := by
  rw [prd_perm K (prod_two K x y A), prd_app, prd_map, prd_map]

theorem paired_two (c x y : V) (A A' : List V) (h : paired K c A A') :
    paired K (K.mul c (K.mul x y)) (prodList K A [x, y]) (prodList K A' [y, x]) :=
  LibEsymProdFE.paired_prod K c (K.mul x y) A A' [x, y] [y, x] h
    ⟨rfl, show K.mul y x = K.mul x y from by lib_ring, trivial⟩

theorem fe_two (c x y : V) (A A' : List V) (h : paired K c A A') (k r : Nat) (hl : A.length * 2 = k + r) :
    K.mul (esym K (prodList K A' [y, x]) k) (LibNewtonLast.pr K (prodList K A [x, y]))
      = K.mul (LibTlatUpPow.pw K (K.mul c (K.mul x y)) k) (esym K (prodList K A [x, y]) r) :=
  LibEsymProdFE.prod_fe K c (K.mul x y) A A' [x, y] [y, x] h ⟨rfl, show K.mul y x = K.mul x y from by lib_ring, trivial⟩ k r hl

theorem pj_two (x y : V) (A : List V) (j : Nat) :
    pj K (prodList K A [x, y]) j = K.mul (K.add (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K y j)) (pj K A j) := by
  have hm := pw_hom K j
  show tr K ((prodList K A [x, y]).map (fun z => LibTlatUpPow.pw K z j)) = _
  rw [LibEsymSymPowTr.tr_perm K (perm_map' _ (prod_two K x y A)), LibEsymProdAlg.map_app',
    LibEsymAltKQBinEe.map_pw_mul, LibEsymAltKQBinEe.map_pw_mul, tr_app, tr_map, tr_map]
  show K.add (K.mul _ (pj K A j)) (K.mul _ (pj K A j)) = _
  lib_ring
end

end LibEsymTensorStd2b

#print axioms LibEsymTensorStd2b.e2_two
#print axioms LibEsymTensorStd2b.h2_two
#print axioms LibEsymTensorStd2b.det_two
#print axioms LibEsymTensorStd2b.paired_two
#print axioms LibEsymTensorStd2b.fe_two
#print axioms LibEsymTensorStd2b.pj_two
