/-
  bsd/PolyRing.lean — BSD goal T39F-E1c-2 (first piece): the normalized polynomials (pnorm a = a) form a
  commutative ring under a + b = pnorm (padd a b), a·b = pnorm (pmul a b), −a = pnorm ((−1)·a), with zero [] and
  one [1], packaged as a DetChain.CRing on the subtype Pt. The laws reduce through canon_eq (equal coefficients give
  equal normal forms) to the coefficient laws of bsd/KPoly and bsd/KRing. With this structure lib_ring proves
  polynomial identities over ℚ[t] (for the Euclidean algorithm of the domain step).
    pn, cpn, padd_nil_l, pone, pRing
  Lean 4 core plus bsd/KRing.
-/
import bsd.KRing

namespace PolyRing
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing DetChain

/-- The normalized polynomials. -/
def Pt : Type := { a : QP // pnorm a = a }

theorem pn (a : QP) : pnorm (pnorm a) = pnorm a := pnorm_idem a

/-- pnorm a has the coefficients of a. -/
theorem cpn (a : QP) : CEq (pnorm a) a := coef_pnorm a

theorem padd_nil_l (a : QP) : padd [] a = a := rfl

theorem pone : pnorm [oneQ] = [oneQ] := rfl

theorem qn (x : Q) : addQ x (mulQ (negQ oneQ) x) = zeroQ := by
  show ratR.add x (ratR.mul (ratR.neg ratR.one) x) = ratR.zero
  lib_ring

/-- **ℚ[t] (normalized polynomials) as a commutative ring.** -/
def pRing : CRing Pt where
  add a b := ⟨pnorm (padd a.1 b.1), pn _⟩
  mul a b := ⟨pnorm (pmul a.1 b.1), pn _⟩
  neg a := ⟨pnorm (pscale (negQ oneQ) a.1), pn _⟩
  zero := ⟨[], rfl⟩
  one := ⟨[oneQ], pone⟩
  add_assoc a b c := Subtype.ext (canon_eq _ _
    (ceq_trans (padd_congr (cpn _) (ceq_refl _))
      (ceq_trans (padd_assoc_c a.1 b.1 c.1) (padd_congr (ceq_refl _) (ceq_symm (cpn _))))))
  add_comm a b := Subtype.ext (canon_eq _ _ (padd_comm_c a.1 b.1))
  zero_add a := Subtype.ext a.2
  add_neg a := Subtype.ext (canon_eq _ [] (fun k => by
    rw [coef_padd, coef_pnorm, coef_pscale, coef_nil]
    exact qn _))
  mul_assoc a b c := Subtype.ext (canon_eq _ _
    (ceq_trans (pmul_congrL c.1 _ _ (cpn _))
      (ceq_trans (pmul_assoc b.1 c.1 a.1) (pmul_congrR (ceq_symm (cpn _)) a.1))))
  mul_comm a b := Subtype.ext (canon_eq _ _ (pmul_comm b.1 a.1))
  one_mul a := Subtype.ext ((canon_eq _ _ (ceq_symm (pshift_mul a.1 0))).trans a.2)
  distrib a b c := Subtype.ext (canon_eq _ _
    (ceq_trans (pmul_congrR (cpn _) a.1)
      (ceq_trans (pmul_padd_l a.1 b.1 c.1) (padd_congr (ceq_symm (cpn _)) (ceq_symm (cpn _))))))

end PolyRing

#print axioms PolyRing.pn
#print axioms PolyRing.cpn
#print axioms PolyRing.padd_nil_l
#print axioms PolyRing.pone
#print axioms PolyRing.qn
#print axioms PolyRing.pRing
