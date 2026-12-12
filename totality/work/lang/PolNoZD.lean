/-
  lang/PolNoZD — polynomials over a field have no zero divisors (LGL P2d-0, T4, Tr20a: 𝔽_p[x] is a domain, for
  Gauss's lemma). Over a field K with a zero test and 1 ≠ 0: if a b = 0 in K[x] then a = 0 or b = 0. Otherwise
  a = [c] a′, b = [c′] b′ with a′, b′ monic (lang/MonicNorm), so a′ b′ = c⁻¹ c′⁻¹ a b = 0, while a′ b′ is monic
  (lang/MonicD.mul_monic).
    pol_nozd
  Lean 4 core plus lang/MonicNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.MonicNorm

namespace PolNoZD

open DetChain
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (scal mulR mul_congr_l mul_congr_r)
open Found.Mot60 (PolT mk polRing mk_val ext_mk)
open ResEuclid (FieldT topNZ topNZ_none topNZ_some mk_nil_ext const_unit)
open MonicD (MonicD monic_ext mul_monic)

/-- **K[x] has no zero divisors.** -/
theorem pol_nozd {R : Type} (K : CRing R) (F : FieldT K) (h10 : K.one = K.zero → False) :
    NoZD (polRing K F.Z) := fun a b hab => by
  cases ha : topNZ K F a.1 with
  | none => exact Or.inl ((mk_val K F.Z a).symm.trans (mk_nil_ext K F a.1 (topNZ_none K F a.1 ha)))
  | some bca =>
  cases hb : topNZ K F b.1 with
  | none => exact Or.inr ((mk_val K F.Z b).symm.trans (mk_nil_ext K F b.1 (topNZ_none K F b.1 hb)))
  | some bcb =>
  apply False.elim
  have ea := MonicNorm.norm_eq K F a bca ha
  have eb := MonicNorm.norm_eq K F b bcb hb
  have u1 := const_unit K F bca.2 (topNZ_some K F a.1 bca ha).1
  have u2 := const_unit K F bcb.2 (topNZ_some K F b.1 bcb hb).1
  have e2 : (polRing K F.Z).mul a b = (polRing K F.Z).mul
      ((polRing K F.Z).mul (mk K F.Z [bca.2]) (mk K F.Z (scal K (F.inv bca.2) a.1)))
      ((polRing K F.Z).mul (mk K F.Z [bcb.2]) (mk K F.Z (scal K (F.inv bcb.2) b.1))) := by
    rw [← ea, ← eb]
  have key : (polRing K F.Z).mul (mk K F.Z (scal K (F.inv bca.2) a.1)) (mk K F.Z (scal K (F.inv bcb.2) b.1))
      = (polRing K F.Z).zero := by
    have s1 : (polRing K F.Z).mul (mk K F.Z (scal K (F.inv bca.2) a.1)) (mk K F.Z (scal K (F.inv bcb.2) b.1))
        = (polRing K F.Z).mul
          ((polRing K F.Z).mul ((polRing K F.Z).mul (mk K F.Z [bca.2]) (mk K F.Z [F.inv bca.2]))
            ((polRing K F.Z).mul (mk K F.Z [bcb.2]) (mk K F.Z [F.inv bcb.2])))
          ((polRing K F.Z).mul (mk K F.Z (scal K (F.inv bca.2) a.1)) (mk K F.Z (scal K (F.inv bcb.2) b.1))) := by
      rw [u1, u2]
      lib_ring
    have s2 : (polRing K F.Z).mul
          ((polRing K F.Z).mul ((polRing K F.Z).mul (mk K F.Z [bca.2]) (mk K F.Z [F.inv bca.2]))
            ((polRing K F.Z).mul (mk K F.Z [bcb.2]) (mk K F.Z [F.inv bcb.2])))
          ((polRing K F.Z).mul (mk K F.Z (scal K (F.inv bca.2) a.1)) (mk K F.Z (scal K (F.inv bcb.2) b.1)))
        = (polRing K F.Z).mul ((polRing K F.Z).mul (mk K F.Z [F.inv bca.2]) (mk K F.Z [F.inv bcb.2]))
          ((polRing K F.Z).mul
            ((polRing K F.Z).mul (mk K F.Z [bca.2]) (mk K F.Z (scal K (F.inv bca.2) a.1)))
            ((polRing K F.Z).mul (mk K F.Z [bcb.2]) (mk K F.Z (scal K (F.inv bcb.2) b.1)))) := by
      lib_ring
    rw [s1, s2, ← e2, hab]
    lib_ring
  -- the product of the monic parts is monic
  have hm := mul_monic K (scal K (F.inv bcb.2) b.1) bcb.1.length (MonicNorm.monic_norm K F b.1 bcb hb)
    bca.1.length (scal K (F.inv bca.2) a.1) (MonicNorm.monic_norm K F a.1 bca ha)
  have hx : Ext K (mulR K (scal K (F.inv bca.2) a.1) (scal K (F.inv bcb.2) b.1))
      ((polRing K F.Z).mul (mk K F.Z (scal K (F.inv bca.2) a.1)) (mk K F.Z (scal K (F.inv bcb.2) b.1))).1 :=
    ext_trans K _ _ _ (mul_congr_l K _ _ _ (ext_symm K _ _ (ext_mk K F.Z (scal K (F.inv bca.2) a.1))))
      (ext_trans K _ _ _ (mul_congr_r K _ _ (ext_symm K _ _ (ext_mk K F.Z (scal K (F.inv bcb.2) b.1))) _)
        (ext_symm K _ _ (ext_mk K F.Z _)))
  have hm2 := monic_ext K _ _ _ hx hm
  rw [key] at hm2
  exact h10 hm2.1.symm

end PolNoZD

#print axioms PolNoZD.pol_nozd
