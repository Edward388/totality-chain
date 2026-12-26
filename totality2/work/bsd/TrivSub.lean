/-
  bsd/TrivSub.lean — BSD goal T39F-E1e (simple transitivity of the trivial torsor from the subtraction identity):
  for the trivial torsor trivT E (the curve acting on itself by the addition cover cov E), the clauses
      (4) for c, c' in E(K) some P in E(K) has mu(P, c) = c'                 (act_trans)
      (5) mu(P, c) = c' = mu(P', c) gives P = P' (projectively)              (act_free)
  of IsTorsorR (stmt/bsdf/ShaR) follow from the subtraction identity SubId: (X + Y) + (-Y) = X, which needs no
  associativity (the negation map is affine and carries chords to chords). SubId is a hypothesis here; its proof is
  the certificate of tools/sub_cert.py with the special cases of the cover.
    SubId        the subtraction identity for every representative
    kt3          a point of E(K) is a vector of three canonical elements
    neg_neg      -(-Y) = Y
    mem_app, kelt_app   canonical entries of a concatenation
    act_trans    clause (4) from SubId
    act_free     clause (5) from SubId
  Lean 4 core plus bsd/TrivAct, bsd/NegPt, bsd/MapsPt, bsd/MapsUniq2, bsd/MapsProp, bsd/PropScale, stmt/bsdf/ShaR.
  Proofs by hand.
-/
import bsd.TrivAct
import bsd.NegPt
import bsd.MapsPt
import bsd.MapsUniq2
import bsd.MapsProp
import bsd.PropScale
import stmt.bsdf.ShaR

namespace TrivSub
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- The subtraction identity (X + Y) + (-Y) = X for every representative. -/
def SubId (E : WCurve) : Prop :=
  ∀ (X1 Y1 Z1 X2 Y2 Z2 : Kt g) (w : List QP), PtE g E [X1.1, Y1.1, Z1.1] → PtE g E [X2.1, Y2.1, Z2.1] → PtE g E w →
    MapsTo g (MapsAtO.cov E) ([X1.1, Y1.1, Z1.1] ++ [X2.1, Y2.1, Z2.1]) w →
    MapsTo g (MapsAtO.cov E) (w ++ [X2.1, (NegPt.negY g n hg hg1 E X2 Y2 Z2).1, Z2.1]) [X1.1, Y1.1, Z1.1]

/-- **A point of E(K) is a vector of three canonical elements.** -/
theorem kt3 (E : WCurve) (P : List QP) (hP : PtE g E P) : ∃ X Y Z : Kt g, P = [X.1, Y.1, Z.1] := by
  obtain ⟨a, b, c, e⟩ := TrivAct.len3 P hP.1.1
  subst e
  exact ⟨⟨a, hP.1.2.1 a (List.Mem.head _)⟩, ⟨b, hP.1.2.1 b (List.Mem.tail _ (List.Mem.head _))⟩,
    ⟨c, hP.1.2.1 c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩, rfl⟩

/-- **-(-Y) = Y.** -/
theorem neg_neg (E : WCurve) (X Y Z : Kt g) :
    NegPt.negY g n hg hg1 E X (NegPt.negY g n hg hg1 E X Y Z) Z = Y := by
  unfold NegPt.negY
  lib_ring

theorem mem_app (a : QP) : ∀ (u v : List QP), a ∈ u ++ v → a ∈ u ∨ a ∈ v
  | [], _, h => Or.inr h
  | _ :: us, v, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app a us v h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem kelt_app (u v : List QP) (hu : ∀ a, a ∈ u → KElt g a) (hv : ∀ a, a ∈ v → KElt g a) :
    ∀ a, a ∈ u ++ v → KElt g a := by
  intro a ha
  cases mem_app a u v ha with
  | inl h => exact hu a h
  | inr h => exact hv a h

/-- **Clause (4): transitivity.** -/
theorem act_trans (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (hS : SubId g n hg hg1 E) :
    ∀ c c', PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c' →
      ∃ P, PtE g E P ∧ MapsToR g (TrivAct.trivT E).mu (P ++ c) c' := by
  intro c c' hc hc'
  obtain ⟨X, Y, Z, ec⟩ := kt3 g E c hc
  obtain ⟨X', Y', Z', ec'⟩ := kt3 g E c' hc'
  subst ec
  subst ec'
  have hneg := NegPt.neg_proj g n hg hg1 hnf E X Y Z hc
  obtain ⟨w, hw, hm⟩ := MapsPt.maps_pt g n hg hg1 hnf hone E hd X'.1 Y'.1 Z'.1 X.1 (NegPt.negY g n hg hg1 E X Y Z).1 Z.1
    hc' hneg
  have h2 := hS X' Y' Z' X (NegPt.negY g n hg hg1 E X Y Z) Z w hc' hneg hw hm
  rw [neg_neg] at h2
  exact ⟨w, hw, hc'.1.2.1, h2⟩

/-- **Clause (5): the acting point is unique.** -/
theorem act_free (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (hS : SubId g n hg hg1 E) :
    ∀ c c' P P', PtE g E P → PtE g E P' → PtX g (TrivAct.trivT E).n (TrivAct.trivT E).eqs c →
      MapsToR g (TrivAct.trivT E).mu (P ++ c) c' → MapsToR g (TrivAct.trivT E).mu (P' ++ c) c' → PropK g P P' := by
  intro c c' P P' hP hP' hc h1 h2
  obtain ⟨X, Y, Z, ec⟩ := kt3 g E c hc
  obtain ⟨X1, Y1, Z1, e1⟩ := kt3 g E P hP
  obtain ⟨X2, Y2, Z2, e2⟩ := kt3 g E P' hP'
  subst ec
  subst e1
  subst e2
  obtain ⟨w, hw, hm⟩ := MapsPt.maps_pt g n hg hg1 hnf hone E hd X1.1 Y1.1 Z1.1 X.1 Y.1 Z.1 hP hc
  have hx1 := kelt_app g _ _ hP.1.2.1 hc.1.2.1
  have hx2 := kelt_app g _ _ hP'.1.2.1 hc.1.2.1
  have pw : PropK g w c' := MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ w c' hx1 hw.1.2.1 h1.1 hm h1.2
  have m2 : MapsTo g (MapsAtO.cov E) ([X2.1, Y2.1, Z2.1] ++ [X.1, Y.1, Z.1]) w :=
    MapsProp.maps_of_prop g n hg hg1 hnf (MapsAtO.cov E) _ c' w h1.1 hw.1.2.1
      (fun tup _ => ValK.valAt_K g n hg hg1 _ hx2 tup) h2.2 (PropScale.prop_symm g n hg hg1 w c' pw) hw.1.2.2
  have s1 := hS X1 Y1 Z1 X Y Z w hP hc hw hm
  have s2 := hS X2 Y2 Z2 X Y Z w hP' hc hw m2
  have hneg := NegPt.neg_proj g n hg hg1 hnf E X Y Z hc
  exact MapsUniq2.maps_uniq2 g n hg hg1 hnf (MapsAtO.cov E) _ _ _ (kelt_app g _ _ hw.1.2.1 hneg.1.2.1)
    hP.1.2.1 hP'.1.2.1 s1 s2

end

end TrivSub

#print axioms TrivSub.SubId
#print axioms TrivSub.kt3
#print axioms TrivSub.neg_neg
#print axioms TrivSub.mem_app
#print axioms TrivSub.kelt_app
#print axioms TrivSub.act_trans
#print axioms TrivSub.act_free
