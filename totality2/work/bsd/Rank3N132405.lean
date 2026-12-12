/-
  bsd/Rank3N132405.lean — T39 (goal G289f-4h-5g): rank E_132405(ℚ) ≤ 3 through Rank3FinalN.rank_le3N, ps = [2, 3, 5, 7, 13, 97]: the Selmer bound
  from AssembleN.img_of_clear (IntDataN, TP132405, Clear132405, Fin132405) and the dependency from DepQ.dep_q with
  q : V → F₂³ the xor-sums of the bit positions [0, 10], [0, 11], [0, 12] of (β.s :: β.b) ++ (β′.s :: β′.b) (chosen by
  tools/g289f4h_r3nk.py), additive on V with zeros exactly E[2] (bsd/VListK checks, rfl).
  With bsd/Rank3Cert (three independent points): rank E_132405(ℚ) = 3. Lean 4 core.
-/
import bsd.Fin132405
import bsd.Part132405
import bsd.AssembleN2
import bsd.VListK
import bsd.DepGraph3

set_option maxRecDepth 200000

namespace Rank3N132405
open DetChain LibRing LibRat LibInt QModel QCls SqUniqueL SqClassL TransStepL StepN DblClsN PtAdd PtAddN PtClsN
  Rank3FinalN QModelN QModelZ Tor132405 AssembleN TP132405  Dep4

def inV' : CL → CL → Bool := VListK.inVK 6 Vlist

theorem isK_of_len (l : List Bool) (h : l.length = 6) : VListK.isLen 6 l = true := by
  obtain ⟨a0, a1, a2, a3, a4, a5, e⟩ := Fin132405.len6 l h
  rw [e]; rfl

theorem beqB_br : ∀ a b : Bool, VListK.beqB a b = TP132405.beqB a b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem beqL_br : ∀ l m : List Bool, VListK.beqL l m = TP132405.beqL l m
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by
    have e1 : VListK.beqL (a :: l) (b :: m) = (VListK.beqB a b && VListK.beqL l m) := rfl
    have e2 : TP132405.beqL (a :: l) (b :: m) = (TP132405.beqB a b && TP132405.beqL l m) := rfl
    rw [e1, e2, beqB_br a b, beqL_br l m]

theorem beq_br (c d : CL) : VListK.beqCL c d = TP132405.beqCL c d := by
  have e1 : VListK.beqCL c d = (VListK.beqB c.s d.s && VListK.beqL c.b d.b) := rfl
  have e2 : TP132405.beqCL c d = (TP132405.beqB c.s d.s && TP132405.beqL c.b d.b) := rfl
  rw [e1, e2, beqB_br, beqL_br]

theorem any_br (β β' : CL) : ∀ l : List (CL × CL),
    l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
      l.any (fun p => TP132405.beqCL p.1 β && TP132405.beqCL p.2 β')
  | [] => rfl
  | a :: l => by
    have e1 : (a :: l).any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β') =
        ((VListK.beqCL a.1 β && VListK.beqCL a.2 β') ||
          l.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
    have e2 : (a :: l).any (fun p => TP132405.beqCL p.1 β && TP132405.beqCL p.2 β') =
        ((TP132405.beqCL a.1 β && TP132405.beqCL a.2 β') ||
          l.any (fun p => TP132405.beqCL p.1 β && TP132405.beqCL p.2 β')) := rfl
    rw [e1, e2, any_br β β' l, beq_br a.1 β, beq_br a.2 β']

theorem inv_br (β β' : CL) : inV' β β' = ((VListK.isLen 6 β.b && VListK.isLen 6 β'.b) && inV132405 β β') := by
  have e : inV' β β' = ((VListK.isLen 6 β.b && VListK.isLen 6 β'.b) &&
      TP132405.Vlist.any (fun p => VListK.beqCL p.1 β && VListK.beqCL p.2 β')) := rfl
  rw [e, any_br β β' TP132405.Vlist]
  rfl

theorem hex132405 (x y : Q) (o : OnEn n132405 x y) (nd : NDn n132405 x) :
    ∃ β β' : CL, WF P132405 β ∧ WF P132405 β' ∧ HCc n132405 P132405 x β β' := by
  obtain ⟨nd0, nd1, _⟩ := nd
  have hx0 : x.num ≠ 0 := fun h => nd0 (Assemble3.num_zero x h)
  have hxn : x.num - Int.ofNat 132405 * Int.ofNat x.den ≠ 0 := fun h => nd1 (by
    rw [show n132405 = nz (Int.ofNat 132405) from rfl, e_nz x (Int.ofNat 132405)]
    exact Assemble3.normQ_zero _ _ _ ((Assemble3.sub_form _ x.num _).trans h))
  obtain ⟨_, _, _, _, _, _, s1, s2, b1, b2, _, _, _, _, l1, l2, _, _, hcl⟩ :=
    IntDataN.int_dataN [3, 5, 7, 13, 97] rfl 132405 Fin132405.hN x y o hx0 hxn
  exact ⟨⟨s1, b1⟩, ⟨s2, b2⟩, l1, l2, hcl⟩

theorem img132405 (x y : Q) (o : OnEn n132405 x y) (nd : NDn n132405 x) :
    ∃ β β' : CL, WF P132405 β ∧ WF P132405 β' ∧ HCc n132405 P132405 x β β' ∧ inV' β β' = true := by
  obtain ⟨β, β', w, w', hc, hv⟩ := AssembleN2.img_of_clear2 n132405 P132405 td132405 H132405 inV132405 vtor132405 hex132405 Part132405.comb Part132405.comb_ok
    Part132405.hfin2 x y o nd
  refine ⟨β, β', w, w', hc, ?_⟩
  rw [inv_br, isK_of_len β.b w, isK_of_len β'.b w', hv]
  rfl

theorem vtorL : ∀ s t : Bool, inV' (tcA P132405 td132405 s t) (tcB P132405 td132405 s t) = true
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
def qv (β β' : CL) : T3 := ⟨qf [0, 10] β β', qf [0, 11] β β', qf [0, 12] β β'⟩

theorem cl_ok : VListK.cl_chk 6 Vlist = true := rfl
theorem lin_ok : VListK.lin_chk Vlist qv = true := rfl
theorem ker_ok : VListK.ker_chk Vlist qv (tcA P132405 td132405) (tcB P132405 td132405) = true := rfl

theorem dep132405 (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (h1 : inV' β1 β1' = true) (h2 : inV' β2 β2' = true)
    (h3 : inV' β3 β3' = true) (h4 : inV' β4 β4' = true) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      sum4C P132405 c β1 β2 β3 β4 = tcA P132405 td132405 s t ∧ sum4C P132405 c β1' β2' β3' β4' = tcB P132405 td132405 s t :=
  DepQ.dep_q P132405 n132405 td132405 inV' rfl (VListK.cl_of_chk 6 Vlist cl_ok) qv rfl (VListK.lin_of_chk 6 Vlist qv lin_ok)
    (VListK.ker_of_chk 6 Vlist qv _ _ ker_ok) β1 β2 β3 β4 β1' β2' β3' β4' h1 h2 h3 h4

/-- **rank E_132405(ℚ) ≤ 3**: any four points have a nonempty subset sum plus a point of E[2] ∪ {O} equal to O or
    with the abscissa of a double. -/
theorem rank_le3_132405 (P1 P2 P3 P4 : Pt) (o1 : OnPtN n132405 P1) (o2 : OnPtN n132405 P2) (o3 : OnPtN n132405 P3)
    (o4 : OnPtN n132405 P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n132405 (sumPN n132405 c P1 P2 P3 P4) (torPN n132405 s t) = Pt.O ∨
      ∃ x y : Q, addN n132405 (sumPN n132405 c P1 P2 P3 P4) (torPN n132405 s t) = Pt.A x y ∧ ∃ xq yq w : Q,
        OnEn n132405 xq yq ∧ ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧
        DoublingGen.x2 ratR zeroQ n132405 (negQ n132405) xq w = x :=
  rank_le3N n132405 P132405 td132405 H132405 inV' img132405 vtorL dep132405 P1 P2 P3 P4 o1 o2 o3 o4

end Rank3N132405

#print axioms Rank3N132405.isK_of_len
#print axioms Rank3N132405.beqB_br
#print axioms Rank3N132405.beqL_br
#print axioms Rank3N132405.beq_br
#print axioms Rank3N132405.any_br
#print axioms Rank3N132405.inv_br
#print axioms Rank3N132405.hex132405
#print axioms Rank3N132405.img132405
#print axioms Rank3N132405.vtorL
#print axioms Rank3N132405.cl_ok
#print axioms Rank3N132405.lin_ok
#print axioms Rank3N132405.ker_ok
#print axioms Rank3N132405.dep132405
#print axioms Rank3N132405.rank_le3_132405
