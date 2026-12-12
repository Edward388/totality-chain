/-
  bsd/Rank3N42486.lean — T39 (goal G289f-4h, check of the general assembly): rank E_42486(ℚ) ≤ 3 obtained from the
  general-n theorem Rank3FinalN.rank_le3N, with the curve inputs translated from the B5 classes of bsd/Assemble3
  (Selmer bound) and bsd/VLin (dependency) into list classes over [2, 3, 73, 97].
    toCL, cls_toCL, hc_toCL      B5 class ↦ list class, same value
    is4, shape4, inVC, shapeV    the set V on list classes
    sum4C_toCL, tcA_toCL, tcB_toCL    subset sums and torsion classes
    img42486, vtor42486, dep42486, H42486    the inputs
    rank_le3_42486               the finite rank bound for n = 42486 through the general theorem
  Lean 4 core plus bsd/Rank3FinalN, bsd/TorGen2, bsd/VLin, bsd/Assemble3.
-/
import bsd.Rank3FinalN
import bsd.TorGen2
import bsd.VLin
import bsd.Assemble3

namespace Rank3N42486
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtAdd PtAddN
  PtClsN PtClsN2 Dep4 Rank3FinalN TorGen TorGen2 TransStep TransStep2

def toCL (β : B5) : CL := ⟨β.s, [β.a, β.b, β.c, β.d]⟩

theorem assoc5 (e a b c d : Int) : e * (a * (b * (c * (d * 1)))) = e * a * b * c * d := by lib_int

theorem cls_toCL (β : B5) : clsL β.s P4 [β.a, β.b, β.c, β.d] = β.cls := assoc5 _ _ _ _ _

theorem cq_toCL (β : B5) : cqL P4 β.s [β.a, β.b, β.c, β.d] = cq β := congrArg castQ (cls_toCL β)

theorem hc_toCL (x : Q) (β1 β2 : B5) (h : HC x β1 β2) : HCc nQ P4 x (toCL β1) (toCL β2) := by
  obtain ⟨s, r, hs, hr, ex, exn⟩ := h
  exact ⟨s, r, hs, hr, ex.trans (congrArg (fun z => ratR.mul z (ratR.mul s s)) (cq_toCL β1).symm),
    exn.trans (congrArg (fun z => ratR.mul z (ratR.mul r r)) (cq_toCL β2).symm)⟩

def is4 : List Bool → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | [_, _, _] => false
  | [_, _, _, _] => true
  | _ :: _ :: _ :: _ :: _ :: _ => false

def g0 : List Bool → Bool
  | [] => false
  | a :: _ => a

def g1 : List Bool → Bool
  | [] => false
  | [_] => false
  | _ :: a :: _ => a

def g2 : List Bool → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | _ :: _ :: a :: _ => a

def g3 : List Bool → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | [_, _, _] => false
  | _ :: _ :: _ :: a :: _ => a

/-- the set V on list classes -/
def inVC (β β' : CL) : Bool :=
  (is4 β.b && is4 β'.b) && VSet.inV β.s (g0 β.b) (g1 β.b) (g2 β.b) (g3 β.b) β'.s (g0 β'.b) (g1 β'.b) (g2 β'.b) (g3 β'.b)

theorem shape4 : ∀ l : List Bool, is4 l = true → ∃ a b c d : Bool, l = [a, b, c, d]
  | [], h => Bool.noConfusion h
  | [_], h => Bool.noConfusion h
  | [_, _], h => Bool.noConfusion h
  | [_, _, _], h => Bool.noConfusion h
  | [a, b, c, d], _ => ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _, h => Bool.noConfusion h

theorem shapeV (β β' : CL) (h : inVC β β' = true) :
    ∃ B B' : B5, β = toCL B ∧ β' = toCL B' ∧ inVB B B' = true := by
  cases β with
  | mk s l =>
    cases β' with
    | mk s' l' =>
      obtain ⟨a, b, c, d, e⟩ := shape4 l (SqUniqueL.and_l (SqUniqueL.and_l h))
      obtain ⟨a', b', c', d', e'⟩ := shape4 l' (SqUniqueL.and_r (SqUniqueL.and_l h))
      subst e; subst e'
      exact ⟨⟨s, a, b, c, d⟩, ⟨s', a', b', c', d'⟩, rfl, rfl, SqUniqueL.and_r h⟩

theorem sum4C_toCL (c : E4) (B1 B2 B3 B4 : B5) :
    sum4C P4 c (toCL B1) (toCL B2) (toCL B3) (toCL B4) = toCL (sum4 c B1 B2 B3 B4) := by
  cases c with
  | mk e1 e2 e3 e4 => cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem tcA_toCL : ∀ s t : Bool, tcA P4 td42486 s t = toCL ⟨s, t, t, t, t⟩
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem tcB_toCL : ∀ s t : Bool, tcB P4 td42486 s t = toCL ⟨s, Bool.xor s t, s, s, s⟩
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem img42486 (x y : Q) (o : OnEn nQ x y) (nd : NDn nQ x) :
    ∃ β β' : CL, WF P4 β ∧ WF P4 β' ∧ HCc nQ P4 x β β' ∧ inVC β β' = true := by
  obtain ⟨β1, β2, hc, hv⟩ := Assemble3.image_in_V x y o nd
  exact ⟨toCL β1, toCL β2, rfl, rfl, hc_toCL x β1 β2 hc, hv⟩

theorem vtor42486 : ∀ s t : Bool, inVC (tcA P4 td42486 s t) (tcB P4 td42486 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem dep42486 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inVC β1 β1' = true) (h2 : inVC β2 β2' = true)
    (h3 : inVC β3 β3' = true) (h4 : inVC β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P4 c β1 β2 β3 β4 = tcA P4 td42486 s t ∧ sum4C P4 c β1' β2' β3' β4' = tcB P4 td42486 s t := by
  obtain ⟨B1, B1', e1, e1', v1⟩ := shapeV β1 β1' h1
  obtain ⟨B2, B2', e2, e2', v2⟩ := shapeV β2 β2' h2
  obtain ⟨B3, B3', e3, e3', v3⟩ := shapeV β3 β3' h3
  obtain ⟨B4, B4', e4, e4', v4⟩ := shapeV β4 β4' h4
  subst e1; subst e1'; subst e2; subst e2'; subst e3; subst e3'; subst e4; subst e4'
  obtain ⟨c, hn, s, t, d1, d2⟩ := VLin.dep_V B1 B2 B3 B4 B1' B2' B3' B4' v1 v2 v3 v4
  refine ⟨c, hn, s, t, ?_, ?_⟩
  · rw [sum4C_toCL, d1, tcA_toCL]
  · rw [sum4C_toCL, d2, tcB_toCL]

theorem H42486 : Hyp nQ P4 td42486 :=
  ⟨chk_P4, pos_P4, tr42486, PtCls.n_ne, h0n_42486, hn0_42486, hm0_42486⟩

/-- **rank E_42486(ℚ) ≤ 3 through the general-n assembly.** -/
theorem rank_le3_42486 (P1 P2 P3 P4' : Pt) (o1 : OnPtN nQ P1) (o2 : OnPtN nQ P2) (o3 : OnPtN nQ P3)
    (o4 : OnPtN nQ P4') :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN nQ (sumPN nQ c P1 P2 P3 P4') (torPN nQ s t) = Pt.O ∨
      ∃ x y : Q, addN nQ (sumPN nQ c P1 P2 P3 P4') (torPN nQ s t) = Pt.A x y ∧ ∃ xq yq w : Q, OnEn nQ xq yq ∧
        ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = x :=
  rank_le3N nQ P4 td42486 H42486 inVC img42486 vtor42486 dep42486 P1 P2 P3 P4' o1 o2 o3 o4

end Rank3N42486

#print axioms Rank3N42486.assoc5
#print axioms Rank3N42486.cls_toCL
#print axioms Rank3N42486.cq_toCL
#print axioms Rank3N42486.hc_toCL
#print axioms Rank3N42486.shape4
#print axioms Rank3N42486.shapeV
#print axioms Rank3N42486.sum4C_toCL
#print axioms Rank3N42486.tcA_toCL
#print axioms Rank3N42486.tcB_toCL
#print axioms Rank3N42486.img42486
#print axioms Rank3N42486.vtor42486
#print axioms Rank3N42486.dep42486
#print axioms Rank3N42486.H42486
#print axioms Rank3N42486.rank_le3_42486
