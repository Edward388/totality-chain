/-
  bsd/Rank3N1254.lean — T39 (goal G289f-4h-5e6): rank E_1254(ℚ) ≤ 3 through the general-n theorem
  Rank3FinalN.rank_le3N, with every curve input proved: the Selmer bound img from AssembleN.img_of_clear (class
  existence IntDataN, translation points TP1254, clearing Clear1254, local obstructions Fin1254) and the dependency
  from DepGraph.dep_graph (V closed under ⊕ and a graph, checked over the 32 classes by rfl, bsd/VList).
    is4_of_len, hex1254, img1254, vtorL, hT1254, dep1254, rank_le3_1254
  With bsd/Rank3Cert (three independent points): rank E_1254(ℚ) = 3.
  Lean 4 core plus bsd/Fin1254, bsd/VList.
-/
import bsd.Fin1254
import bsd.VList

set_option maxRecDepth 200000

namespace Rank3N1254
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor1254 AssembleN TP1254 Clear1254 VList Dep4

def inV' : CL → CL → Bool := inVL Vlist

theorem is4_of_len (l : List Bool) (h : l.length = 4) : is4 l = true := by
  obtain ⟨a, b, c, d, e⟩ := DepGraph.len4' l h
  rw [e]; rfl

theorem hex1254 (x y : Q) (o : OnEn n1254 x y) (nd : NDn n1254 x) :
    ∃ β β' : CL, WF P1254 β ∧ WF P1254 β' ∧ HCc n1254 P1254 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 1254 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n1254 = nz (Int.ofNat 1254) from rfl, e_nz x (Int.ofNat 1254)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [3, 11, 19] rfl 1254 Fin1254.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img1254 (x y : Q) (o : OnEn n1254 x y) (nd : NDn n1254 x) :
    ∃ β β' : CL, WF P1254 β ∧ WF P1254 β' ∧ HCc n1254 P1254 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := img_of_clear n1254 P1254 td1254 H1254 inV1254 vtor1254 hex1254 comb comb_ok
    hclr1254 Fin1254.hfin1254 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  show ((is4 β.b && is4 β'.b) && inV1254 β β') = true
  rw [is4_of_len β.b w, is4_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P1254 td1254 s t) (tcB P1254 td1254 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem hT1254 : ∀ s t : Bool, tcA P1254 td1254 s t = ⟨s, [t, t, t, t]⟩
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem cl1254 : cl_chk Vlist = true := rfl
theorem fn1254 : fn_chk Vlist = true := rfl

theorem dep1254 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P1254 c β1 β2 β3 β4 = tcA P1254 td1254 s t ∧ sum4C P1254 c β1' β2' β3' β4' = tcB P1254 td1254 s t :=
  DepGraph.dep_graph P1254 rfl n1254 td1254 inV' rfl (wf_of_inVL P1254 rfl Vlist) (cl_of_chk Vlist cl1254)
    (fn_of_chk Vlist fn1254) vtorL hT1254 β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_1254(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_1254 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n1254 P1) (o2 : OnPtN n1254 P2) (o3 : OnPtN n1254 P3)
    (o4 : OnPtN n1254 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n1254 (sumPN n1254 c P1 P2 P3 P4) (torPN n1254 s t) = Pt.O ∨
      ∃ x y : Q, addN n1254 (sumPN n1254 c P1 P2 P3 P4) (torPN n1254 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n1254 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n1254 (negQ n1254) xq w = x :=
  rank_le3N n1254 P1254 td1254 H1254 inV' img1254 vtorL dep1254 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N1254

#print axioms Rank3N1254.is4_of_len
#print axioms Rank3N1254.hex1254
#print axioms Rank3N1254.img1254
#print axioms Rank3N1254.vtorL
#print axioms Rank3N1254.hT1254
#print axioms Rank3N1254.cl1254
#print axioms Rank3N1254.fn1254
#print axioms Rank3N1254.dep1254
#print axioms Rank3N1254.rank_le3_1254
