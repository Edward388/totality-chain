/-
  bsd/Rank3N50629.lean — T39 (goal G289f-4h-5g): rank E_50629(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 197, 257]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP50629, Clear50629, Fin50629) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 6], [0, 7], [2, 3] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_50629(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin50629
import bsd.Part50629
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N50629
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor50629 AssembleN TP50629  Dep4

def inV' : CL → CL → Bool := VListK.inVK 3 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 3) : VListK.isLen 3 l = true := by
  obtain ⟨a, b, c, e⟩ := DepGraph3.len3' l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP50629.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP50629.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP50629.beqL (a :: l) (b :: m) = (TP50629.beqB a b && TP50629.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP50629.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP50629.beqCL c d = (TP50629.beqB c.s d.s && TP50629.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP50629.beqCL p.1 β && TP50629.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP50629.beqCL p.1 β && TP50629.beqCL p.2 β') =
        ((TP50629.beqCL a.1 β && TP50629.beqCL a.2 β') ||
          l.any (fun p => TP50629.beqCL p.1 β && TP50629.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 3 β.b && VListK.isLen 3 β'.b) && inV50629 β β') := by
  have e : inV' β β' = ((VListK.isLen 3 β.b && VListK.isLen 3 β'.b) &&
      TP50629.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP50629.Vlist]
  rfl

theorem hex50629 (x y : Q) (o : OnEn n50629 x y) (nd : NDn n50629 x) :
    ∃ β β' : CL, WF P50629 β ∧ WF P50629 β' ∧ HCc n50629 P50629 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 50629 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n50629 = nz (Int.ofNat 50629) from rfl, e_nz x (Int.ofNat 50629)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [197, 257] rfl 50629 Fin50629.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img50629 (x y : Q) (o : OnEn n50629 x y) (nd : NDn n50629 x) :
    ∃ β β' : CL, WF P50629 β ∧ WF P50629 β' ∧ HCc n50629 P50629 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n50629 P50629 td50629 H50629 inV50629 vtor50629 hex50629 Part50629.comb Part50629.comb_ok
    Part50629.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P50629 td50629 s t) (tcB P50629 td50629 s t) = true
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
def qv (β β' : CL) : T3 := ⟨qf [0, 6] β β', qf [0, 7] β β', qf [2, 3] β β'⟩

theorem cl_ok : VListK.cl_chk 3 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P50629 td50629) (tcB P50629 td50629) = true := rfl

theorem dep50629 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P50629 c β1 β2 β3 β4 = tcA P50629 td50629 s t ∧ sum4C P50629 c β1' β2' β3' β4' = tcB P50629 td50629 s t :=
  DepQ.dep_q P50629 n50629 td50629 inV' rfl (VListK.cl_of_chk 3 Vlist cl_ok) qv rfl (VListK.lin_of_chk 3 Vlist qv lin_ok)
    (VListK.ker_of_chk 3 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_50629(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_50629 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n50629 P1) (o2 : OnPtN n50629 P2) (o3 : OnPtN n50629 P3)
    (o4 : OnPtN n50629 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n50629 (sumPN n50629 c P1 P2 P3 P4) (torPN n50629 s t) = Pt.O ∨
      ∃ x y : Q, addN n50629 (sumPN n50629 c P1 P2 P3 P4) (torPN n50629 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n50629 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n50629 (negQ n50629) xq w = x :=
  rank_le3N n50629 P50629 td50629 H50629 inV' img50629 vtorL dep50629 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N50629

#print axioms Rank3N50629.isK_of_len
#print axioms Rank3N50629.beqB_br
#print axioms Rank3N50629.beqL_br
#print axioms Rank3N50629.beq_br
#print axioms Rank3N50629.any_br
#print axioms Rank3N50629.inv_br
#print axioms Rank3N50629.hex50629
#print axioms Rank3N50629.img50629
#print axioms Rank3N50629.vtorL
#print axioms Rank3N50629.cl_ok
#print axioms Rank3N50629.lin_ok
#print axioms Rank3N50629.ker_ok
#print axioms Rank3N50629.dep50629
#print axioms Rank3N50629.rank_le3_50629
