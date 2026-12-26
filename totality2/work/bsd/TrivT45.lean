/-
  bsd/TrivT45.lean — BSD goal T39F-E1e-11 (clauses 4 and 5 of the trivial torsor): the subtraction identity
  (P1 + P2) + (-P2) = P1 holds at every pair of points of E(K) (bsd/TrivSub.SubId), from its affine case
  (bsd/SubAffG.sub_aff) and the reduction bsd/SubSplit.sub_split; so the action of E(K) on the trivial torsor is
  transitive (clause 4, bsd/TrivSub.act_trans) and free (clause 5, bsd/TrivSub.act_free), with no hypothesis left.
    sub_id       SubId for every curve with disc E /= 0
    trans4       clause 4 of IsTorsorR for the trivial torsor
    free5        clause 5 of IsTorsorR for the trivial torsor
  Lean 4 core plus bsd/SubAffG. Proofs by hand.
-/
import bsd.SubAffG

namespace TrivT45
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr SubChord SubTan

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- **The subtraction identity at every pair of points.** -/
theorem sub_id (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) : TrivSub.SubId g n hg hg1 E :=
  SubSplit.sub_split g n hg hg1 hnf hone E hd (SubAffG.sub_aff g n hg hg1 hnf hone E hd)

include hg hg1 in
/-- **Clause 4: the action on the trivial torsor is transitive.** -/
theorem trans4 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    ∀ c c', PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c' →
      ∃ P, PtE g E P ∧ MapsToR g (TrivAct.trivT E).mu (P ++ c) c' :=
  TrivSub.act_trans g n hg hg1 hnf hone E hd (sub_id g n hg hg1 hnf hone E hd)

include hg hg1 in
/-- **Clause 5: the action on the trivial torsor is free.** -/
theorem free5 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) :
    ∀ c c' P P', PtE g E P → PtE g E P' → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      MapsToR g (TrivAct.trivT E).mu (P ++ c) c' → MapsToR g (TrivAct.trivT E).mu (P' ++ c) c' → PropK g P P' :=
  TrivSub.act_free g n hg hg1 hnf hone E hd (sub_id g n hg hg1 hnf hone E hd)

end

end TrivT45

#print axioms TrivT45.sub_id
#print axioms TrivT45.trans4
#print axioms TrivT45.free5
