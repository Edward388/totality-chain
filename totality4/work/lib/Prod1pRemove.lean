/-
  lib/Prod1pRemove.lean — T46 shared library: removal sums of Π (1 + x).

    prod1p_remove   Σ_i Π_{j≠i}(1 + x_j) + Σ_i x_i Π_{j≠i}(1 + x_j) = n · Π (1 + x)      (any commutative ring)
    prod1p_R1_le    x_i ≥ 0:  Σ_i Π_{j≠i}(1 + x_j) ≤ n · Π (1 + x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEsym
import lib.Weierstrass
import lib.EsymStep

namespace LibProd1pRemove
open DetChain LibRing LibNewton YMChain LibPascalLC LibDerivEsym LibEulerEsym LibEsymSumProd LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

theorem prod1p_remove : ∀ l : List R,
    K.add (R1 K (prod1p K) l) (Rw K (prod1p K) l) = K.mul (castN K l.length) (prod1p K l)
  | [] => by show K.add K.zero K.zero = K.mul K.zero K.one; lib_ring
  | c :: l => by
    have e1 : R1 K (fun o => prod1p K (c :: o)) l = K.mul (K.add K.one c) (R1 K (prod1p K) l) :=
      R1_smul K (K.add K.one c) l (prod1p K)
    have e2 : Rw K (fun o => prod1p K (c :: o)) l = K.mul (K.add K.one c) (Rw K (prod1p K) l) :=
      Rw_smul K (K.add K.one c) l (prod1p K)
    have ih := prod1p_remove l
    show K.add (K.add (prod1p K l) (R1 K (fun o => prod1p K (c :: o)) l))
        (K.add (K.mul c (prod1p K l)) (Rw K (fun o => prod1p K (c :: o)) l)) =
      K.mul (K.add K.one (castN K l.length)) (K.mul (K.add K.one c) (prod1p K l))
    rw [e1, e2]
    have : K.add (K.add (prod1p K l) (K.mul (K.add K.one c) (R1 K (prod1p K) l)))
        (K.add (K.mul c (prod1p K l)) (K.mul (K.add K.one c) (Rw K (prod1p K) l))) =
      K.add (K.mul (K.add K.one c) (prod1p K l))
        (K.mul (K.add K.one c) (K.add (R1 K (prod1p K) l) (Rw K (prod1p K) l))) := by lib_ring
    rw [this, ih]; lib_ring

theorem prod1p_R1_le (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    O.le (R1 K (prod1p K) l) (K.mul (castN K l.length) (prod1p K l)) := by
  rw [← prod1p_remove K l]
  have h := LibEsymStep.Rw_ge_R1 K O K.zero (O.le_refl _) l (prod1p K) hx (fun o ho => prod1p_nn K O o ho)
  have h0 : O.le K.zero (Rw K (prod1p K) l) := congr_le K O (by lib_ring) rfl h
  exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_refl (R1 K (prod1p K) l)) h0)

end LibProd1pRemove

#print axioms LibProd1pRemove.prod1p_remove
#print axioms LibProd1pRemove.prod1p_R1_le
