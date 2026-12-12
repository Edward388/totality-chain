/-
  bsd/Rank3N51359.lean — T39 (goal G289f-4h-5g): rank E_51359(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 7, 11, 23, 29]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP51359, Clear51359, Fin51359) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 9], [0, 11], [2, 4] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_51359(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin51359
import bsd.Part51359
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N51359
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor51359 AssembleN TP51359  Dep4

def inV' : CL → CL → Bool := VListK.inVK 5 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 5) : VListK.isLen 5 l = true := by
  obtain ⟨a, b, c, d, f, e⟩ := Fin51359.len5 l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP51359.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP51359.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP51359.beqL (a :: l) (b :: m) = (TP51359.beqB a b && TP51359.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP51359.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP51359.beqCL c d = (TP51359.beqB c.s d.s && TP51359.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP51359.beqCL p.1 β && TP51359.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP51359.beqCL p.1 β && TP51359.beqCL p.2 β') =
        ((TP51359.beqCL a.1 β && TP51359.beqCL a.2 β') ||
          l.any (fun p => TP51359.beqCL p.1 β && TP51359.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) && inV51359 β β') := by
  have e : inV' β β' = ((VListK.isLen 5 β.b && VListK.isLen 5 β'.b) &&
      TP51359.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP51359.Vlist]
  rfl

theorem hex51359 (x y : Q) (o : OnEn n51359 x y) (nd : NDn n51359 x) :
    ∃ β β' : CL, WF P51359 β ∧ WF P51359 β' ∧ HCc n51359 P51359 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 51359 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n51359 = nz (Int.ofNat 51359) from rfl, e_nz x (Int.ofNat 51359)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [7, 11, 23, 29] rfl 51359 Fin51359.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img51359 (x y : Q) (o : OnEn n51359 x y) (nd : NDn n51359 x) :
    ∃ β β' : CL, WF P51359 β ∧ WF P51359 β' ∧ HCc n51359 P51359 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n51359 P51359 td51359 H51359 inV51359 vtor51359 hex51359 Part51359.comb Part51359.comb_ok
    Part51359.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P51359 td51359 s t) (tcB P51359 td51359 s t) = true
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
def qv (β β' : CL) : T3 := ⟨qf [0, 9] β β', qf [0, 11] β β', qf [2, 4] β β'⟩

theorem cl_ok : VListK.cl_chk 5 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P51359 td51359) (tcB P51359 td51359) = true := rfl

theorem dep51359 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P51359 c β1 β2 β3 β4 = tcA P51359 td51359 s t ∧ sum4C P51359 c β1' β2' β3' β4' = tcB P51359 td51359 s t :=
  DepQ.dep_q P51359 n51359 td51359 inV' rfl (VListK.cl_of_chk 5 Vlist cl_ok) qv rfl (VListK.lin_of_chk 5 Vlist qv lin_ok)
    (VListK.ker_of_chk 5 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_51359(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_51359 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n51359 P1) (o2 : OnPtN n51359 P2) (o3 : OnPtN n51359 P3)
    (o4 : OnPtN n51359 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n51359 (sumPN n51359 c P1 P2 P3 P4) (torPN n51359 s t) = Pt.O ∨
      ∃ x y : Q, addN n51359 (sumPN n51359 c P1 P2 P3 P4) (torPN n51359 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n51359 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n51359 (negQ n51359) xq w = x :=
  rank_le3N n51359 P51359 td51359 H51359 inV' img51359 vtorL dep51359 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N51359

#print axioms Rank3N51359.isK_of_len
#print axioms Rank3N51359.beqB_br
#print axioms Rank3N51359.beqL_br
#print axioms Rank3N51359.beq_br
#print axioms Rank3N51359.any_br
#print axioms Rank3N51359.inv_br
#print axioms Rank3N51359.hex51359
#print axioms Rank3N51359.img51359
#print axioms Rank3N51359.vtorL
#print axioms Rank3N51359.cl_ok
#print axioms Rank3N51359.lin_ok
#print axioms Rank3N51359.ker_ok
#print axioms Rank3N51359.dep51359
#print axioms Rank3N51359.rank_le3_51359
