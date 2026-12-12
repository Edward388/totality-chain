/-
  bsd/Rank3N147934.lean — T39 (goal G289f-4h-5g): rank E_147934(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 17, 19, 229]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP147934, Clear147934, Fin147934) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 7], [0, 8], [1, 2] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_147934(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin147934
import bsd.Part147934
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N147934
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor147934 AssembleN TP147934  Dep4

def inV' : CL → CL → Bool := VListK.inVK 4 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 4) : VListK.isLen 4 l = true := by
  obtain ⟨a, b, c, d, e⟩ := DepGraph.len4' l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP147934.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP147934.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP147934.beqL (a :: l) (b :: m) = (TP147934.beqB a b && TP147934.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP147934.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP147934.beqCL c d = (TP147934.beqB c.s d.s && TP147934.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP147934.beqCL p.1 β && TP147934.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP147934.beqCL p.1 β && TP147934.beqCL p.2 β') =
        ((TP147934.beqCL a.1 β && TP147934.beqCL a.2 β') ||
          l.any (fun p => TP147934.beqCL p.1 β && TP147934.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 4 β.b && VListK.isLen 4 β'.b) && inV147934 β β') := by
  have e : inV' β β' = ((VListK.isLen 4 β.b && VListK.isLen 4 β'.b) &&
      TP147934.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP147934.Vlist]
  rfl

theorem hex147934 (x y : Q) (o : OnEn n147934 x y) (nd : NDn n147934 x) :
    ∃ β β' : CL, WF P147934 β ∧ WF P147934 β' ∧ HCc n147934 P147934 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 147934 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n147934 = nz (Int.ofNat 147934) from rfl, e_nz x (Int.ofNat 147934)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [17, 19, 229] rfl 147934 Fin147934.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img147934 (x y : Q) (o : OnEn n147934 x y) (nd : NDn n147934 x) :
    ∃ β β' : CL, WF P147934 β ∧ WF P147934 β' ∧ HCc n147934 P147934 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n147934 P147934 td147934 H147934 inV147934 vtor147934 hex147934 Part147934.comb Part147934.comb_ok
    Part147934.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P147934 td147934 s t) (tcB P147934 td147934 s t) = true
  | false, false => rfl
  | true, false => rfl
  | false, true => rfl
  | true, true => rfl

def bitsOf (β β' : CL) : List Bool := (β.s :: β.b) ++ (β'.s :: β'.b)
def nthB : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthB l i
def qf (S : List Nat) (β β' : CL) : Bool := S.foldl (fun a i => Bool.xor a (nthB (bitsOf β β') i)) false
def qv (β β' : CL) : T3 := ⟨qf [0, 7] β β', qf [0, 8] β β', qf [1, 2] β β'⟩

theorem cl_ok : VListK.cl_chk 4 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P147934 td147934) (tcB P147934 td147934) = true := rfl

theorem dep147934 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P147934 c β1 β2 β3 β4 = tcA P147934 td147934 s t ∧ sum4C P147934 c β1' β2' β3' β4' = tcB P147934 td147934 s t :=
  DepQ.dep_q P147934 n147934 td147934 inV' rfl (VListK.cl_of_chk 4 Vlist cl_ok) qv rfl (VListK.lin_of_chk 4 Vlist qv lin_ok)
    (VListK.ker_of_chk 4 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_147934(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_147934 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n147934 P1) (o2 : OnPtN n147934 P2) (o3 : OnPtN n147934 P3)
    (o4 : OnPtN n147934 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n147934 (sumPN n147934 c P1 P2 P3 P4) (torPN n147934 s t) = Pt.O ∨
      ∃ x y : Q, addN n147934 (sumPN n147934 c P1 P2 P3 P4) (torPN n147934 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n147934 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n147934 (negQ n147934) xq w = x :=
  rank_le3N n147934 P147934 td147934 H147934 inV' img147934 vtorL dep147934 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N147934

#print axioms Rank3N147934.isK_of_len
#print axioms Rank3N147934.beqB_br
#print axioms Rank3N147934.beqL_br
#print axioms Rank3N147934.beq_br
#print axioms Rank3N147934.any_br
#print axioms Rank3N147934.inv_br
#print axioms Rank3N147934.hex147934
#print axioms Rank3N147934.img147934
#print axioms Rank3N147934.vtorL
#print axioms Rank3N147934.cl_ok
#print axioms Rank3N147934.lin_ok
#print axioms Rank3N147934.ker_ok
#print axioms Rank3N147934.dep147934
#print axioms Rank3N147934.rank_le3_147934
