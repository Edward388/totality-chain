/-
  lang/MonicNorm — a nonzero polynomial over a field is a constant times a monic one (LGL P2d-0, T4, Tr19). Over a
  field K with a zero test, if the top nonzero coefficient of P is c at index e (ResEuclid.topNZ P = some (b, c),
  e = |b|), then
      c⁻¹ P is monic of degree e  and  P = [c] · (c⁻¹ P);                                   (monic_norm, norm_eq)
  if e = 0, P is a unit.                                                                    (deg0_unit)
    monic_norm, norm_eq, deg0_unit
  Lean 4 core plus lang/IrrPow; proofs by hand (lib_ring), no axioms.
-/
import lang.IrrPow

namespace MonicNorm

open DetChain
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal coef_scal)
open Found.Mot60 (PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT topNZ topNZ_some const_unit)
open HenselDeg (mk_scal mk_cmul)
open MonicD (MonicD)

variable {R : Type} (K : CRing R) (F : FieldT K)

/-- **c⁻¹ P is monic of degree e.** -/
theorem monic_norm (P : List R) (bc : List R × R) (ht : topNZ K F P = some bc) :
    MonicD K (scal K (F.inv bc.2) P) bc.1.length := by
  have ts := topNZ_some K F P bc ht
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coef_scal, ts.2.1 bc.1.length, NormCoprime.coef_app_len]
    exact F.inv_mul bc.2 ts.1
  · rw [coef_scal, ts.2.1 i, NormCoprime.coef_app_gt K bc.2 bc.1 i hi]
    exact mul_zero K _

/-- **P = [c] · (c⁻¹ P).** -/
theorem norm_eq (P : PolT K F.Z) (bc : List R × R) (ht : topNZ K F P.1 = some bc) :
    P = (polRing K F.Z).mul (mk K F.Z [bc.2]) (mk K F.Z (scal K (F.inv bc.2) P.1)) := by
  have ts := topNZ_some K F P.1 bc ht
  rw [← mk_scal]
  have e : Ext K P.1 (scal K bc.2 (scal K (F.inv bc.2) P.1)) := fun i => by
    rw [coef_scal, coef_scal, ← K.mul_assoc, K.mul_comm bc.2 (F.inv bc.2), F.inv_mul bc.2 ts.1, K.one_mul]
  exact (mk_val K F.Z P).symm.trans (mk_eq K F.Z _ _ e)

/-- **a polynomial whose top coefficient sits at index 0 is a unit.** -/
theorem deg0_unit (P : PolT K F.Z) (bc : List R × R) (ht : topNZ K F P.1 = some bc) (h0 : bc.1.length = 0) :
    Exists fun w : PolT K F.Z => (polRing K F.Z).mul P w = (polRing K F.Z).one := by
  have ts := topNZ_some K F P.1 bc ht
  have hb : bc.1 = [] := by
    cases hb' : bc.1 with
    | nil => rfl
    | cons a l =>
      rw [hb'] at h0
      exact Nat.noConfusion h0
  have e : Ext K P.1 [bc.2] := by
    have e1 := ts.2.1
    rw [hb] at e1
    exact e1
  refine ⟨mk K F.Z [F.inv bc.2], ?_⟩
  rw [← mk_val K F.Z P, mk_eq K F.Z _ _ e]
  exact const_unit K F bc.2 ts.1

end MonicNorm

#print axioms MonicNorm.monic_norm
#print axioms MonicNorm.norm_eq
#print axioms MonicNorm.deg0_unit
