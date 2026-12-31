/-
  bsd/AssocRed.lean — BSD goal T39F-E1e-3m (clause 3 of the trivial torsor reduced to associativity of window 1's
  law on the points of E(K)): over K = Q[t]/(g), g in normal form with 1 /= 0 and disc E /= 0.
  The statement TrivC3.AssocCov quantifies over cover values W1 of any length; the cover reads only the first three
  entries of each point, and a list such as [0, y] is read as [0 : y : 1], so that form is not what the torsor
  clause should ask (BSD_LOG 2026-12-25). Here W1 is a point of E(K) (AssocCovP), as in the standard torsor axiom.
    from_inj     fromPt is injective up to proportionality
    toP_of_prop  a point proportional to fromPt T has toP equal to T
    WAssoc       wadd (window 1's law in Weierstrass form) is associative on toP of points of E(K)
    AssocCovP    the cover is associative on points
    assoc_red    WAssoc gives AssocCovP (bsd/CovP.cov_p at the four pairs)
    clause3P     clause 3 of the trivial torsor with w1 a point, from AssocCovP and RelMaps
    clause3_of   WAssoc gives clause3P (with bsd/RelMapsPf.rel_maps)
  WAssoc is the remaining input: window 1's lang/ChordGroupAssocAll.assoc_full through lang/WeierBridge.weier_assoc.
  Lean 4 core plus bsd/RelMapsPf. Proofs by hand.
-/
import bsd.RelMapsPf

namespace AssocRed
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  ChordGroup WeierBridge

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

include hg hg1 in
/-- **fromPt is injective up to proportionality.** -/
theorem from_inj (hone : kone g ≠ []) :
    ∀ A B : Pt (Kt g), PropK g (WAffAdd.fromPt g A) (WAffAdd.fromPt g B) → A = B
  | Pt.O, Pt.O, _ => rfl
  | Pt.O, Pt.A _ y, h => by
    have e : kmul g (kone g) (kone g) = kmul g [] y.1 := h 1 2
    exact absurd ((kmul_one g n hg hg1 _ (kone_K g n hg hg1)).symm.trans (e.trans (PropScale.nil_kmul g n hg hg1 _)))
      hone
  | Pt.A _ y, Pt.O, h => by
    have e : kmul g (kone g) (kone g) = kmul g y.1 [] := h 2 1
    exact absurd ((kmul_one g n hg hg1 _ (kone_K g n hg hg1)).symm.trans
      (e.trans ((kmul_comm g n hg hg1 _ _).trans (PropScale.nil_kmul g n hg hg1 _)))) hone
  | Pt.A x y, Pt.A x' y', h => by
    have e0 : kmul g x.1 (kone g) = kmul g (kone g) x'.1 := h 0 2
    have e1 : kmul g y.1 (kone g) = kmul g (kone g) y'.1 := h 1 2
    have ex : x = x' := Subtype.ext ((kmul_one g n hg hg1 _ x.2).symm.trans
      (e0.trans ((kmul_comm g n hg hg1 _ _).trans (kmul_one g n hg hg1 _ x'.2))))
    have ey : y = y' := Subtype.ext ((kmul_one g n hg hg1 _ y.2).symm.trans
      (e1.trans ((kmul_comm g n hg hg1 _ _).trans (kmul_one g n hg hg1 _ y'.2))))
    rw [ex, ey]

include hg hg1 in
/-- **A point proportional to fromPt T has toP equal to T.** -/
theorem toP_of_prop (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (X Y Z : Kt g) (hP : PtE g E [X.1, Y.1, Z.1])
    (T : Pt (Kt g)) (h : PropK g [X.1, Y.1, Z.1] (WAffAdd.fromPt g T)) : ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X Y Z = T := by
  have rp := RelMapsPf.rep_prop g n hg hg1 hnf hone E X Y Z hP
  obtain ⟨a, ha, hne⟩ := hP.1.2.2
  obtain ⟨k, hk⟩ := MapsUniq.mem_idx a hne _ ha
  exact from_inj g n hg hg1 hone _ T (PropTrans.prop_trans g n hg hg1 hnf _ _ _ (CovW.from_K g n hg hg1 _) hP.1.2.1
    (CovW.from_K g n hg hg1 _) k hk (PropScale.prop_symm g n hg hg1 _ _ rp) h)

/-- Window 1's law (Weierstrass form) is associative on toP of points of E(K). -/
def WAssoc (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) : Prop :=
  ∀ X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 : Kt g, PtE g E [X1.1, Y1.1, Z1.1] → PtE g E [X2.1, Y2.1, Z2.1] →
    PtE g E [X3.1, Y3.1, Z3.1] →
    wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X3 Y3 Z3) = wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X3 Y3 Z3))

/-- The cover is associative on points of E(K). -/
def AssocCovP (E : WCurve) : Prop :=
  ∀ (P Q S R W1 W2 W3 : List QP), PtE g E P → PtE g E Q → PtE g E S → PtE g E R → PtE g E W1 →
    MapsToR g (MapsAtO.cov E) (P ++ Q) R → MapsToR g (MapsAtO.cov E) (Q ++ S) W1 →
    MapsToR g (MapsAtO.cov E) (P ++ W1) W2 → MapsToR g (MapsAtO.cov E) (R ++ S) W3 → PropK g W2 W3

include hg hg1 in
/-- **WAssoc gives AssocCovP.** -/
theorem assoc_red (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0)
    (hA : WAssoc g n hg hg1 hnf hone E) : AssocCovP g E := by
  intro P Q S R W1 W2 W3 hP hQ hS hR hW1 m1 m2 m3 m4
  obtain ⟨X1, Y1, Z1, e1⟩ := TrivSub.kt3 g E P hP
  obtain ⟨X2, Y2, Z2, e2⟩ := TrivSub.kt3 g E Q hQ
  obtain ⟨X3, Y3, Z3, e3⟩ := TrivSub.kt3 g E S hS
  obtain ⟨X4, Y4, Z4, e4⟩ := TrivSub.kt3 g E R hR
  obtain ⟨X5, Y5, Z5, e5⟩ := TrivSub.kt3 g E W1 hW1
  subst e1
  subst e2
  subst e3
  subst e4
  subst e5
  have c1 := CovP.cov_p g n hg hg1 hnf hone E hd X2 Y2 Z2 X3 Y3 Z3 hQ hS _ m2.1 m2.2
  have f1 := toP_of_prop g n hg hg1 hnf hone E X5 Y5 Z5 hW1 _ c1
  have c0 := CovP.cov_p g n hg hg1 hnf hone E hd X1 Y1 Z1 X2 Y2 Z2 hP hQ _ m1.1 m1.2
  have f0 := toP_of_prop g n hg hg1 hnf hone E X4 Y4 Z4 hR _ c0
  have c2 := CovP.cov_p g n hg hg1 hnf hone E hd X1 Y1 Z1 X5 Y5 Z5 hP hW1 _ m3.1 m3.2
  have c3 := CovP.cov_p g n hg hg1 hnf hone E hd X4 Y4 Z4 X3 Y3 Z3 hR hS _ m4.1 m4.2
  rw [f1] at c2
  rw [f0, hA X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 hP hQ hS] at c3
  obtain ⟨k, hk⟩ := RelMapsPf.from_idx g hone (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X1 Y1 Z1) (wadd (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) (kofIntK g n hg hg1 (LawTup9.aρ E 0)) (kofIntK g n hg hg1 (LawTup9.aρ E 1)) (kofIntK g n hg hg1 (LawTup9.aρ E 2)) (kofIntK g n hg hg1 (LawTup9.aρ E 3)) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X2 Y2 Z2) (ToPG.toP (kRing g n hg hg1) (KFD.kFD g n hg hg1 hnf hone) X3 Y3 Z3)))
  exact PropTrans.prop_trans g n hg hg1 hnf W2 _ W3 m3.1 (CovW.from_K g n hg hg1 _) m4.1 k hk c2
    (PropScale.prop_symm g n hg hg1 _ _ c3)

include hg hg1 in
/-- **Clause (3) of the trivial torsor with w1 a point, from AssocCovP and RelMaps.** -/
theorem clause3P (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0)
    (hA : AssocCovP g E) (hR : TrivC3.RelMaps g E) :
    ∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs w1 →
      AddRelK g E P Q R → MapsToR g (TrivAct.trivT E).mu (Q ++ c) w1 → MapsToR g (TrivAct.trivT E).mu (P ++ w1) w2 →
      MapsToR g (TrivAct.trivT E).mu (R ++ c) w2 := by
  intro P Q R c w1 w2 hP hQ hRp hc hw1 hrel h1 h2
  obtain ⟨X, Y, Z, eR⟩ := TrivSub.kt3 g E R hRp
  obtain ⟨X', Y', Z', ec⟩ := TrivSub.kt3 g E c hc
  have hRc : PtE g E [X.1, Y.1, Z.1] := by rw [← eR]; exact hRp
  have hcc : PtE g E [X'.1, Y'.1, Z'.1] := by rw [← ec]; exact hc
  obtain ⟨w3, hw3, hm3⟩ := MapsPt.maps_pt g n hg hg1 hnf hone E hd X.1 Y.1 Z.1 X'.1 Y'.1 Z'.1 hRc hcc
  rw [← eR, ← ec] at hm3
  have hx : ∀ a, a ∈ R ++ c → KElt g a := TrivSub.kelt_app g _ _ hRp.1.2.1 hc.1.2.1
  have hPQ : MapsToR g (MapsAtO.cov E) (P ++ Q) R := ⟨hRp.1.2.1, hR P Q R hP hQ hRp hrel⟩
  have p23 : PropK g w2 w3 := hA P Q c R w1 w2 w3 hP hQ hc hRp hw1 hPQ h1 h2 ⟨hw3.1.2.1, hm3⟩
  exact ⟨h2.1, MapsProp.maps_of_prop g n hg hg1 hnf (MapsAtO.cov E) (R ++ c) w3 w2 hw3.1.2.1 h2.1
    (fun tup _ => ValK.valAt_K g n hg hg1 (R ++ c) hx tup) hm3 (PropScale.prop_symm g n hg hg1 w2 w3 p23) h2.2.1⟩

include hg hg1 in
/-- **WAssoc gives clause (3) of the trivial torsor (w1 a point).** -/
theorem clause3_of (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0)
    (hA : WAssoc g n hg hg1 hnf hone E) :
    ∀ P Q R c w1 w2, PtE g E P → PtE g E Q → PtE g E R → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs w1 →
      AddRelK g E P Q R → MapsToR g (TrivAct.trivT E).mu (Q ++ c) w1 → MapsToR g (TrivAct.trivT E).mu (P ++ w1) w2 →
      MapsToR g (TrivAct.trivT E).mu (R ++ c) w2 :=
  clause3P g n hg hg1 hnf hone E hd (assoc_red g n hg hg1 hnf hone E hd hA)
    (RelMapsPf.rel_maps g n hg hg1 hnf hone E hd)

end

end AssocRed

#print axioms AssocRed.from_inj
#print axioms AssocRed.toP_of_prop
#print axioms AssocRed.WAssoc
#print axioms AssocRed.AssocCovP
#print axioms AssocRed.assoc_red
#print axioms AssocRed.clause3P
#print axioms AssocRed.clause3_of
