/-
  lang/QuotRel — lifting a relation from K[x]/(G) to a multiple of G in K[x] (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-1a). The reduction K[x] → K[x]/(G) is a ring map (qredH). If the homogenised polynomial of a conjugate
  vanishes in the quotient, Q(P(θ); d) = 0 in K[θ] = K[x]/(G), then in K[x]
      Q(P(x); d(x)) = s(x) · G(x)                                                               (rel_lift)
  which is the relation hq z d 0 cs 1 = H₀ Q needed by lang/HqMap.rel_transfer (with H₀ = G).
    qredH, rel_lift
  Lean 4 core plus lang/ClassEqW, lang/HqMap; proofs by hand (lib_ring), no axioms.
-/
import lang.ClassEqW
import lang.HqMap

namespace QuotRel

open DetChain LibRing HomVal
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT polRing)
open PolQuotZ (QT qRing qred Gm)

section
variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-- the reduction K[x] → K[x]/(G) as a ring map. -/
def qredH : RHom (polRing K Z) (qRing K Z h) where
  f := qred K Z h
  add := AdjRootZ.qred_add K Z h
  mul := AdjRootZ.qred_mul K Z h
  neg := AdjRootZ.qred_neg K Z h
  zero := rfl
  one := rfl

/-- **a relation vanishing in K[x]/(G) is a multiple of G in K[x].** -/
theorem rel_lift (P d : PolT K Z) (cs : List (PolT K Z))
    (e : hq (qRing K Z h) (qred K Z h P) (qred K Z h d) 0 (cs.map (qred K Z h)) (qRing K Z h).one
      = (qRing K Z h).zero) :
    Exists fun s : PolT K Z => hq (polRing K Z) P d 0 cs (polRing K Z).one = (polRing K Z).mul s (Gm K Z h) := by
  have e2 := HqMap.hq_map (polRing K Z) (qRing K Z h) (qredH K Z h) P d cs 0 (polRing K Z).one
  have e3 : qred K Z h (hq (polRing K Z) P d 0 cs (polRing K Z).one) = qred K Z h (polRing K Z).zero :=
    e2.trans e
  obtain ⟨s, hs⟩ := ClassEqW.cg_of_qred K Z h _ _ e3
  refine ⟨s, ?_⟩
  rw [hs]
  lib_ring

end

end QuotRel

#print axioms QuotRel.qredH
#print axioms QuotRel.rel_lift
