/-
  bsd/TrivC3.lean — BSD goal T39F-E1e-3d (clause 3 of the trivial torsor, reduced to associativity of the cover):
  for the trivial torsor trivT E (E acting on itself by the addition cover cov E), clause (3) of IsTorsorR,
      P + Q = R,  Q + c = w1,  P + w1 = w2   =>   R + c = w2,
  follows from two named statements:
    AssocCov   (P + Q) + S and P + (Q + S) agree as values of the cover (associativity of the chord-tangent law,
               to be carried over from window 1's ChordGroupAssocAll.assoc_full through WeierBridge)
    RelMaps    the relation AddRelK of stmt/bsdf/Sha agrees with the cover (P + Q = R gives cov(P, Q) = R)
  The value of the cover at (R, c) exists (bsd/MapsPt.maps_pt), AssocCov makes it proportional to w2, and a
  proportional nonzero vector is again a value (bsd/MapsProp.maps_of_prop).
    AssocCov, RelMaps   the two statements
    clause3             clause (3) from them
  Lean 4 core plus bsd/TrivSub. Proofs by hand.
-/
import bsd.TrivSub

namespace TrivC3
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- Associativity of the addition cover on E(K). -/
def AssocCov (E : WCurve) : Prop :=
  ∀ (P Q S R W1 W2 W3 : List QP), PtE g E P → PtE g E Q → PtE g E S → PtE g E R →
    MapsToR g (MapsAtO.cov E) (P ++ Q) R → MapsToR g (MapsAtO.cov E) (Q ++ S) W1 →
    MapsToR g (MapsAtO.cov E) (P ++ W1) W2 → MapsToR g (MapsAtO.cov E) (R ++ S) W3 → PropK g W2 W3

/-- The addition relation agrees with the cover. -/
def RelMaps (E : WCurve) : Prop :=
  ∀ (P Q R : List QP), PtE g E P → PtE g E Q → PtE g E R → AddRelK g E P Q R → MapsTo g (MapsAtO.cov E) (P ++ Q) R

include hg hg1 in
/-- **Clause (3) of the trivial torsor from AssocCov and RelMaps.** -/
theorem clause3 (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0)
    (hA : AssocCov g E) (hR : RelMaps g E) :
    ∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      AddRelK g E P Q R → MapsToR g (TrivAct.trivT E).mu (Q ++ c) w1 → MapsToR g (TrivAct.trivT E).mu (P ++ w1) w2 →
      MapsToR g (TrivAct.trivT E).mu (R ++ c) w2 := by
  intro P Q R c w1 w2 hP hQ hRp hc hrel h1 h2
  obtain ⟨X, Y, Z, eR⟩ := TrivSub.kt3 g E R hRp
  obtain ⟨X', Y', Z', ec⟩ := TrivSub.kt3 g E c hc
  have hRc : PtE g E [X.1, Y.1, Z.1] := by rw [← eR]; exact hRp
  have hcc : PtE g E [X'.1, Y'.1, Z'.1] := by rw [← ec]; exact hc
  obtain ⟨w3, hw3, hm3⟩ := MapsPt.maps_pt g n hg hg1 hnf hone E hd X.1 Y.1 Z.1 X'.1 Y'.1 Z'.1 hRc hcc
  rw [← eR, ← ec] at hm3
  have hx : ∀ a, a ∈ R ++ c → KElt g a := TrivSub.kelt_app g _ _ hRp.1.2.1 hc.1.2.1
  have hPQ : MapsToR g (MapsAtO.cov E) (P ++ Q) R := ⟨hRp.1.2.1, hR P Q R hP hQ hRp hrel⟩
  have p23 : PropK g w2 w3 := hA P Q c R w1 w2 w3 hP hQ hc hRp hPQ h1 h2 ⟨hw3.1.2.1, hm3⟩
  exact ⟨h2.1, MapsProp.maps_of_prop g n hg hg1 hnf (MapsAtO.cov E) (R ++ c) w3 w2 hw3.1.2.1 h2.1
    (fun tup _ => ValK.valAt_K g n hg hg1 (R ++ c) hx tup) hm3 (PropScale.prop_symm g n hg hg1 w2 w3 p23) h2.2.1⟩

end

end TrivC3

#print axioms TrivC3.AssocCov
#print axioms TrivC3.RelMaps
#print axioms TrivC3.clause3
