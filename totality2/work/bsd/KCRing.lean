/-
  bsd/KCRing.lean — BSD goal T39F-E1c-0 (fifth piece): the canonical elements of ℚ[t]/(g) (KElt g a) form a
  commutative ring under kadd, kmul, kneg with zero [] and one kone g, packaged as a DetChain.CRing on the subtype
  Kt g, for g of length n + 1 with coefficient 1 at n. Every NF g has such n (nf_monic). With this structure the
  ring normalizer lib_ring proves polynomial identities in every number field of the fixed statements.
    kadd_K, kmul_K, kneg_K, nil_K, kone_K, kRing, nf_monic
  Lean 4 core plus bsd/KRing.
-/
import bsd.KRing

namespace KCRing
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing DetChain

/-- The canonical elements of ℚ[t]/(g). -/
def Kt (g : QP) : Type := { a : QP // KElt g a }

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
theorem kadd_K (a b : QP) : KElt g (kadd g a b) := pmod_idem g n hg hg1 (padd a b)

include hg hg1 in
theorem kmul_K (a b : QP) : KElt g (kmul g a b) := pmod_idem g n hg hg1 (pmul a b)

include hg hg1 in
theorem kneg_K (a : QP) : KElt g (kneg g a) := pmod_idem g n hg hg1 (pscale (negQ oneQ) a)

include hg hg1 in
theorem nil_K : KElt g [] := pmod_nil g n hg hg1

include hg hg1 in
theorem kone_K : KElt g (kone g) := pmod_idem g n hg hg1 [qI 1]

/-- **ℚ[t]/(g) as a commutative ring.** -/
def kRing : CRing (Kt g) where
  add a b := ⟨kadd g a.1 b.1, kadd_K g n hg hg1 a.1 b.1⟩
  mul a b := ⟨kmul g a.1 b.1, kmul_K g n hg hg1 a.1 b.1⟩
  neg a := ⟨kneg g a.1, kneg_K g n hg hg1 a.1⟩
  zero := ⟨[], nil_K g n hg hg1⟩
  one := ⟨kone g, kone_K g n hg hg1⟩
  add_assoc a b c := Subtype.ext (kadd_assoc g n hg hg1 a.1 b.1 c.1)
  add_comm a b := Subtype.ext (kadd_comm g n hg hg1 a.1 b.1)
  zero_add a := Subtype.ext ((kadd_comm g n hg hg1 [] a.1).trans (kadd_nil g a.1 a.2))
  add_neg a := Subtype.ext (kadd_kneg g n hg hg1 a.1)
  mul_assoc a b c := Subtype.ext (kmul_assoc g n hg hg1 a.1 b.1 c.1)
  mul_comm a b := Subtype.ext (kmul_comm g n hg hg1 a.1 b.1)
  one_mul a := Subtype.ext ((kmul_comm g n hg hg1 (kone g) a.1).trans (kmul_one g n hg hg1 a.1 a.2))
  distrib a b c := Subtype.ext (kmul_kadd g n hg hg1 a.1 b.1 c.1)

end

/-- **Every NF g is monic of length n + 1.** -/
theorem nf_monic : ∀ g : QP, NF g → ∃ n, g.length = n + 1 ∧ coef g n = oneQ
  | [], h => (Nat.not_succ_le_zero 1 h.2.1).elim
  | x :: l, h => ⟨l.length, rfl, (coef_last x l).symm.trans h.2.2.1⟩

end KCRing

#print axioms KCRing.kadd_K
#print axioms KCRing.kmul_K
#print axioms KCRing.kneg_K
#print axioms KCRing.nil_K
#print axioms KCRing.kone_K
#print axioms KCRing.kRing
#print axioms KCRing.nf_monic
