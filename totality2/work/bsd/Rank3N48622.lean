/-
  bsd/Rank3N48622.lean — T39 (goal G289f-4h-5e6): rank E_48622(ℚ) ≤ 3 through the general-n theorem
  Rank3FinalN.rank_le3N, with every curve input proved: the Selmer bound img from AssembleN.img_of_clear (class
  existence IntDataN, translation points TP48622, clearing Clear48622, local obstructions Fin48622) and the dependency
  from DepGraph.dep_graph (V closed under ⊕ and a graph, checked over the 32 classes by rfl, bsd/VList).
    is4_of_len, beqB_br, beqL_br, beq_br, any_br, inv_br, hex48622, img48622, vtorL, hT48622, dep48622, rank_le3_48622
  With bsd/Rank3Cert (three independent points): rank E_48622(ℚ) = 3.
  Lean 4 core plus bsd/Fin48622, bsd/VList.
-/
import bsd.Fin48622
import bsd.Clear48622
import bsd.VList

set_option maxRecDepth 200000

namespace Rank3N48622
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor48622 AssembleN TP48622 Clear48622 VList Dep4

def inV' : CL → CL → Bool := inVL Vlist

theorem is4_of_len (l : List Bool) (h : l.length = 4) : is4 l = true := by
  obtain ⟨a, b, c, d, e⟩ := DepGraph.len4' l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, TP1254.beqB a b = TP48622.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, TP1254.beqL l m = TP48622.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : TP1254.beqL (a :: l) (b :: m) = (TP1254.beqB a b && TP1254.beqL l m) := rfl
    have e2 : TP48622.beqL (a :: l) (b :: m) = (TP48622.beqB a b && TP48622.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : TP1254.beqCL c d = TP48622.beqCL c d := by
  have e1 : TP1254.beqCL c d = (TP1254.beqB c.s d.s && TP1254.beqL c.b d.b) := rfl
  have e2 : TP48622.beqCL c d = (TP48622.beqB c.s d.s && TP48622.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => TP1254.beqCL p.1 β && TP1254.beqCL p.2 β') =
      l.any (fun p => TP48622.beqCL p.1 β && TP48622.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => TP1254.beqCL p.1 β && TP1254.beqCL p.2 β') =
        ((TP1254.beqCL a.1 β && TP1254.beqCL a.2 β') ||
          l.any (fun p => TP1254.beqCL p.1 β && TP1254.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP48622.beqCL p.1 β && TP48622.beqCL p.2 β') =
        ((TP48622.beqCL a.1 β && TP48622.beqCL a.2 β') ||
          l.any (fun p => TP48622.beqCL p.1 β && TP48622.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((is4 β.b && is4 β'.b) && inV48622 β β') := by
  have e : inV' β β' = ((is4 β.b && is4 β'.b) &&
      TP48622.Vlist.any (fun p => TP1254.beqCL p.1 β && TP1254.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP48622.Vlist]
  rfl

theorem hex48622 (x y : Q) (o : OnEn n48622 x y) (nd : NDn n48622 x) :
    ∃ β β' : CL, WF P48622 β ∧ WF P48622 β' ∧ HCc n48622 P48622 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 48622 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n48622 = nz (Int.ofNat 48622) from rfl, e_nz x (Int.ofNat 48622)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [7, 23, 151] rfl 48622 Fin48622.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img48622 (x y : Q) (o : OnEn n48622 x y) (nd : NDn n48622 x) :
    ∃ β β' : CL, WF P48622 β ∧ WF P48622 β' ∧ HCc n48622 P48622 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := img_of_clear n48622 P48622 td48622 H48622 inV48622 vtor48622 hex48622 comb comb_ok
    hclr48622 Fin48622.hfin48622 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, is4_of_len β.b w, is4_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P48622 td48622 s t) (tcB P48622 td48622 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem hT48622 : ∀ s t : Bool, tcA P48622 td48622 s t = ⟨s, [t, t, t, t]⟩
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

theorem cl48622 : cl_chk Vlist = true := rfl
theorem fn48622 : fn_chk Vlist = true := rfl

theorem dep48622 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P48622 c β1 β2 β3 β4 = tcA P48622 td48622 s t ∧ sum4C P48622 c β1' β2' β3' β4' = tcB P48622 td48622 s t :=
  DepGraph.dep_graph P48622 rfl n48622 td48622 inV' rfl (wf_of_inVL P48622 rfl Vlist) (cl_of_chk Vlist cl48622)
    (fn_of_chk Vlist fn48622) vtorL hT48622 β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_48622(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_48622 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n48622 P1) (o2 : OnPtN n48622 P2) (o3 : OnPtN n48622 P3)
    (o4 : OnPtN n48622 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n48622 (sumPN n48622 c P1 P2 P3 P4) (torPN n48622 s t) = Pt.O ∨
      ∃ x y : Q, addN n48622 (sumPN n48622 c P1 P2 P3 P4) (torPN n48622 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n48622 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n48622 (negQ n48622) xq w = x :=
  rank_le3N n48622 P48622 td48622 H48622 inV' img48622 vtorL dep48622 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N48622

#print axioms Rank3N48622.is4_of_len
#print axioms Rank3N48622.beqB_br
#print axioms Rank3N48622.beqL_br
#print axioms Rank3N48622.beq_br
#print axioms Rank3N48622.any_br
#print axioms Rank3N48622.inv_br
#print axioms Rank3N48622.hex48622
#print axioms Rank3N48622.img48622
#print axioms Rank3N48622.vtorL
#print axioms Rank3N48622.hT48622
#print axioms Rank3N48622.cl48622
#print axioms Rank3N48622.fn48622
#print axioms Rank3N48622.dep48622
#print axioms Rank3N48622.rank_le3_48622
