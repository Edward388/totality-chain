/-
  bsd/Rank3N186295.lean — T39 (goal G289f-4h-5g): rank E_186295(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 5, 19, 37, 53]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP186295, Clear186295, Fin186295) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 8], [0, 10], [0, 11] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_186295(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin186295
import bsd.Part186295
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N186295
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor186295 AssembleN TP186295  Dep4

def inV' : CL → CL → Bool := VListK.inVK 5 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 5) : VListK.isLen 5 l = true := by
  obtain ⟨a, b, c, d, f, e⟩ := Fin186295.len5 l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP186295.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP186295.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP186295.beqL (a :: l) (b :: m) = (TP186295.beqB a b && TP186295.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP186295.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP186295.beqCL c d = (TP186295.beqB c.s d.s && TP186295.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP186295.beqCL p.1 β && TP186295.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP186295.beqCL p.1 β && TP186295.beqCL p.2 β') =
        ((TP186295.beqCL a.1 β && TP186295.beqCL a.2 β') ||
          l.any (fun p => TP186295.beqCL p.1 β && TP186295.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) && inV186295 β β') := by
  have e : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) &&
      TP186295.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP186295.Vlist]
  rfl

theorem hex186295 (x y : Q) (o : OnEn n186295 x y) (nd : NDn n186295 x) :
    ∃ β β' : CL, WF P186295 β ∧ WF P186295 β' ∧ HCc n186295 P186295 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 186295 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n186295 = nz (Int.ofNat 186295) from rfl, e_nz x (Int.ofNat 186295)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [5, 19, 37, 53] rfl 186295 Fin186295.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img186295 (x y : Q) (o : OnEn n186295 x y) (nd : NDn n186295 x) :
    ∃ β β' : CL, WF P186295 β ∧ WF P186295 β' ∧ HCc n186295 P186295 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n186295 P186295 td186295 H186295 inV186295 vtor186295 hex186295 Part186295.comb Part186295.comb_ok
    Part186295.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P186295 td186295 s t) (tcB P186295 td186295 s t) = true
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
def qv (β β' : CL) : T3 := ⟨qf [0, 8] β β', qf [0, 10] β β', qf [0, 11] β β'⟩

theorem cl_ok : VListK.cl_chk 5 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P186295 td186295) (tcB P186295 td186295) = true := rfl

theorem dep186295 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P186295 c β1 β2 β3 β4 = tcA P186295 td186295 s t ∧ sum4C P186295 c β1' β2' β3' β4' = tcB P186295 td186295 s t :=
  DepQ.dep_q P186295 n186295 td186295 inV' rfl (VListK.cl_of_chk 5 Vlist cl_ok) qv rfl (VListK.lin_of_chk 5 Vlist qv lin_ok)
    (VListK.ker_of_chk 5 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_186295(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_186295 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n186295 P1) (o2 : OnPtN n186295 P2) (o3 : OnPtN n186295 P3)
    (o4 : OnPtN n186295 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n186295 (sumPN n186295 c P1 P2 P3 P4) (torPN n186295 s t) = Pt.O ∨
      ∃ x y : Q, addN n186295 (sumPN n186295 c P1 P2 P3 P4) (torPN n186295 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n186295 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n186295 (negQ n186295) xq w = x :=
  rank_le3N n186295 P186295 td186295 H186295 inV' img186295 vtorL dep186295 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N186295

#print axioms Rank3N186295.isK_of_len
#print axioms Rank3N186295.beqB_br
#print axioms Rank3N186295.beqL_br
#print axioms Rank3N186295.beq_br
#print axioms Rank3N186295.any_br
#print axioms Rank3N186295.inv_br
#print axioms Rank3N186295.hex186295
#print axioms Rank3N186295.img186295
#print axioms Rank3N186295.vtorL
#print axioms Rank3N186295.cl_ok
#print axioms Rank3N186295.lin_ok
#print axioms Rank3N186295.ker_ok
#print axioms Rank3N186295.dep186295
#print axioms Rank3N186295.rank_le3_186295
