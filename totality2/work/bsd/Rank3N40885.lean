/-
  bsd/Rank3N40885.lean — T39 (goal G289f-4h-5g): rank E_40885(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 5, 13, 17, 37]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP40885, Clear40885, Fin40885) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 8], [0, 9], [0, 10] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_40885(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin40885
import bsd.Part40885
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N40885
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor40885 AssembleN TP40885  Dep4

def inV' : CL → CL → Bool := VListK.inVK 5 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 5) : VListK.isLen 5 l = true := by
  obtain ⟨a, b, c, d, f, e⟩ := Fin40885.len5 l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP40885.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP40885.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP40885.beqL (a :: l) (b :: m) = (TP40885.beqB a b && TP40885.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP40885.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP40885.beqCL c d = (TP40885.beqB c.s d.s && TP40885.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP40885.beqCL p.1 β && TP40885.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP40885.beqCL p.1 β && TP40885.beqCL p.2 β') =
        ((TP40885.beqCL a.1 β && TP40885.beqCL a.2 β') ||
          l.any (fun p => TP40885.beqCL p.1 β && TP40885.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) && inV40885 β β') := by
  have e : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) &&
      TP40885.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP40885.Vlist]
  rfl

theorem hex40885 (x y : Q) (o : OnEn n40885 x y) (nd : NDn n40885 x) :
    ∃ β β' : CL, WF P40885 β ∧ WF P40885 β' ∧ HCc n40885 P40885 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 40885 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n40885 = nz (Int.ofNat 40885) from rfl, e_nz x (Int.ofNat 40885)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [5, 13, 17, 37] rfl 40885 Fin40885.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img40885 (x y : Q) (o : OnEn n40885 x y) (nd : NDn n40885 x) :
    ∃ β β' : CL, WF P40885 β ∧ WF P40885 β' ∧ HCc n40885 P40885 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n40885 P40885 td40885 H40885 inV40885 vtor40885 hex40885 Part40885.comb Part40885.comb_ok
    Part40885.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P40885 td40885 s t) (tcB P40885 td40885 s t) = true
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
def qv (β β' : CL) : T3 := ⟨qf [0, 8] β β', qf [0, 9] β β', qf [0, 10] β β'⟩

theorem cl_ok : VListK.cl_chk 5 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P40885 td40885) (tcB P40885 td40885) = true := rfl

theorem dep40885 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P40885 c β1 β2 β3 β4 = tcA P40885 td40885 s t ∧ sum4C P40885 c β1' β2' β3' β4' = tcB P40885 td40885 s t :=
  DepQ.dep_q P40885 n40885 td40885 inV' rfl (VListK.cl_of_chk 5 Vlist cl_ok) qv rfl (VListK.lin_of_chk 5 Vlist qv lin_ok)
    (VListK.ker_of_chk 5 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_40885(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_40885 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n40885 P1) (o2 : OnPtN n40885 P2) (o3 : OnPtN n40885 P3)
    (o4 : OnPtN n40885 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n40885 (sumPN n40885 c P1 P2 P3 P4) (torPN n40885 s t) = Pt.O ∨
      ∃ x y : Q, addN n40885 (sumPN n40885 c P1 P2 P3 P4) (torPN n40885 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n40885 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n40885 (negQ n40885) xq w = x :=
  rank_le3N n40885 P40885 td40885 H40885 inV' img40885 vtorL dep40885 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N40885

#print axioms Rank3N40885.isK_of_len
#print axioms Rank3N40885.beqB_br
#print axioms Rank3N40885.beqL_br
#print axioms Rank3N40885.beq_br
#print axioms Rank3N40885.any_br
#print axioms Rank3N40885.inv_br
#print axioms Rank3N40885.hex40885
#print axioms Rank3N40885.img40885
#print axioms Rank3N40885.vtorL
#print axioms Rank3N40885.cl_ok
#print axioms Rank3N40885.lin_ok
#print axioms Rank3N40885.ker_ok
#print axioms Rank3N40885.dep40885
#print axioms Rank3N40885.rank_le3_40885
