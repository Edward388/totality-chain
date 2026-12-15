/-
  bsd/ThreeNz.lean — BSD goal T39F-E1c-4 -3 (the point (O, O)): in K = Q[t]/(g) with 1 ≠ 0 the integer 3 is not
  zero (1/3 is a rational constant of K, and 3 · (1/3) = 1), so the addition law L9 = bsd/LawTup9 does not vanish at
  (O, O): its Y entry there is 3 (bsd/LawAtO.Y3_OO).
    kofQ, kofQ_mul     rational constants of K and their product
    three_ne           3 ≠ 0 in the chain's Q
    three_nz           kofInt g 3 ≠ [] when kone g ≠ []
    nz_O_O             the statement (the NzK clause of MapsTo at (O, O))
  Lean 4 core plus bsd/LawAtO, bsd/KInt. Proofs by hand.
-/
import bsd.LawAtO
import bsd.KInt
import bsd.PropScale

namespace ThreeNz
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

theorem three_ne : qI 3 ≠ zeroQ := by
  intro h
  have e : (qI 3).num = zeroQ.num := congrArg Q.num h
  have e1 : Int.ofNat 3 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- A rational constant of K. -/
def kofQ (r : Q) : QP := pmod g [r]

include hg hg1 in
theorem kofQ_mul (a b : Q) : kmul g (kofQ g a) (kofQ g b) = pmod g [mulQ a b] :=
  pmod_eq g n hg hg1 (cong_trans g (cong_pmul g (cong_symm g (pmod_cong g [a])) (cong_symm g (pmod_cong g [b])))
    (cong_of_ceq g (KDom.mul_single a b)))

include hg hg1 in
/-- **3 is not zero in K.** -/
theorem three_nz (hone : kone g ≠ []) : kofInt g 3 ≠ [] := by
  intro h
  apply hone
  have e := kofQ_mul g n hg hg1 (qI 3) (invQ (qI 3))
  have e3 : kofQ g (qI 3) = [] := h
  rw [e3, mul_invQ (qI 3) three_ne, PropScale.nil_kmul g n hg hg1] at e
  exact e.symm

/-- **L9 does not vanish at (O, O).** -/
theorem nz_O_O (hone : kone g ≠ []) (E : WCurve) :
    NzK (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]
      ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) := by
  refine ⟨evalK g (LawTup9.tupY3 E)
      ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val),
    List.Mem.tail _ (List.Mem.head _), ?_⟩
  rw [← eval_val g n hg hg1, LawAtO.Y3_OO]
  exact three_nz g n hg hg1 hone

end

end ThreeNz

#print axioms ThreeNz.three_ne
#print axioms ThreeNz.kofQ
#print axioms ThreeNz.kofQ_mul
#print axioms ThreeNz.three_nz
#print axioms ThreeNz.nz_O_O
