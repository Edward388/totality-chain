/-
  lib/EsymRatio.lean — T46 shared library: iterating (k+1) e_(k+1) ≤ e_1 e_k.

    esym_ratio   x_i ≥ 0:  (k+1)…(k+j) · e_(k+j) ≤ e_1^j · e_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHRatio

namespace LibEsymRatio
open DetChain LibRing LibNewton YMChain LibPascalLC LibHHRatio

variable {R : Type} (K : CRing R) (O : ORing K)

theorem esym_ratio (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) : ∀ j,
    O.le (K.mul (rf K k j) (esym K l (k + j))) (K.mul (pw K (esym K l 1) j) (esym K l k))
  | 0 => by
    show O.le (K.mul K.one (esym K l k)) (K.mul K.one (esym K l k))
    exact O.le_refl _
  | j + 1 => by
    have he := LibEsymTP2.esym_nn K O l hx 1
    have ih := O.mul_le_mul_right _ _ _ (esym_ratio l hx k j) he
    have h2 := O.mul_le_mul_right _ _ _ (LibEsymE1.e1_ek_all K O l hx (k + j)) (rf_nn K O k j)
    show O.le (K.mul (K.mul (rf K k j) (castN K (k + j + 1))) (esym K l (k + j + 1)))
      (K.mul (K.mul (pw K (esym K l 1) j) (esym K l 1)) (esym K l k))
    have a1 : O.le (K.mul (K.mul (rf K k j) (castN K (k + j + 1))) (esym K l (k + j + 1)))
        (K.mul (K.mul (rf K k j) (esym K l (k + j))) (esym K l 1)) :=
      congr_le K O (by lib_ring) (by lib_ring) h2
    have a2 : O.le (K.mul (K.mul (rf K k j) (esym K l (k + j))) (esym K l 1))
        (K.mul (K.mul (pw K (esym K l 1) j) (esym K l 1)) (esym K l k)) :=
      congr_le K O rfl (by lib_ring) ih
    exact O.le_trans _ _ _ a1 a2

end LibEsymRatio

#print axioms LibEsymRatio.esym_ratio
