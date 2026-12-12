/-
  bsd/Rank3Final.lean — T39 (goal G289e-7d): rank E_42486(ℚ) ≤ 3 in finite form.  For any four rational points
  P₁, …, P₄ of E : y² = x³ − 42486²x there are a nonempty subset S ⊆ {1, 2, 3, 4} and a point T ∈ E[2] ∪ {O} with
      Σ_{i∈S} Pᵢ + T = O   or   x(Σ_{i∈S} Pᵢ + T) = x(2Q) for a rational point Q,
  the sums being the chord–tangent sums of bsd/PtAdd.  So E(ℚ)/2E(ℚ) has at most 2⁵ elements (with E[2] of order 4),
  i.e. rank ≤ 3; with bsd/Rank3Cert12 (three independent points) the rank is 3.
  Proof: every point has a class in V (O, E[2], or Assemble3.image_in_V); classes are additive (PtCls2.cls_add);
  four classes in V are dependent modulo δ(E[2]) (VLin.dep_V); a point of class 0 is O or has x = x(2Q) (Kernel2).
    sel, sumP, torP          subset sums and the points of E[2]
    on_sumP, cls_sumP        on the curve, class = subset sum of classes
    cls_exists               every point has a class in V
    on_torP, cls_torP        T_{s,t} and its class s·δ(T0) ⊕ t·δ(T1)
    kernel_pt                class 0 ⇒ O or x = x(2Q)
    rank_le3                 the statement above
  Lean 4 core plus bsd/PtCls2, bsd/VLin, bsd/Assemble3, bsd/Kernel2.
-/
import bsd.PtCls2
import bsd.VLin
import bsd.Assemble3

namespace Rank3Final
open DetChain LibRing LibRat QModel QCls B5S TransStep TransStep2 StepFull PtAdd QDec DblCls PtCls PtCls2 Dep4

def sel (e : Bool) (P : Pt) : Pt :=
  match e with
  | true => P
  | false => Pt.O

def sumP (c : E4) (P1 P2 P3 P4 : Pt) : Pt :=
  add (add (sel c.e1 P1) (sel c.e2 P2)) (add (sel c.e3 P3) (sel c.e4 P4))

theorem on_sel (e : Bool) (P : Pt) (o : OnPt P) : OnPt (sel e P) := by
  cases e with
  | true => exact o
  | false => exact trivial

theorem cls_sel (e : Bool) (P : Pt) (β β' : B5) (c : ClsPt P β β') : ClsPt (sel e P) (selB e β) (selB e β') := by
  cases e with
  | true => exact c
  | false => exact ⟨rfl, rfl⟩

theorem on_sumP (c : E4) (P1 P2 P3 P4 : Pt) (o1 : OnPt P1) (o2 : OnPt P2) (o3 : OnPt P3) (o4 : OnPt P4) :
    OnPt (sumP c P1 P2 P3 P4) :=
  on_add _ _ (on_add _ _ (on_sel _ _ o1) (on_sel _ _ o2)) (on_add _ _ (on_sel _ _ o3) (on_sel _ _ o4))

theorem cls_sumP (c : E4) (P1 P2 P3 P4 : Pt) (o1 : OnPt P1) (o2 : OnPt P2) (o3 : OnPt P3) (o4 : OnPt P4)
    (β1 β2 β3 β4 β1' β2' β3' β4' : B5) (c1 : ClsPt P1 β1 β1') (c2 : ClsPt P2 β2 β2') (c3 : ClsPt P3 β3 β3')
    (c4 : ClsPt P4 β4 β4') :
    ClsPt (sumP c P1 P2 P3 P4) (sum4 c β1 β2 β3 β4) (sum4 c β1' β2' β3' β4') :=
  cls_add _ _ _ _ _ _ (on_add _ _ (on_sel _ _ o1) (on_sel _ _ o2)) (on_add _ _ (on_sel _ _ o3) (on_sel _ _ o4))
    (cls_add _ _ _ _ _ _ (on_sel _ _ o1) (on_sel _ _ o2) (cls_sel _ _ _ _ c1) (cls_sel _ _ _ _ c2))
    (cls_add _ _ _ _ _ _ (on_sel _ _ o3) (on_sel _ _ o4) (cls_sel _ _ _ _ c3) (cls_sel _ _ _ _ c4))

/-- every point has a class in V -/
theorem cls_exists : ∀ P : Pt, OnPt P →
    ∃ β β' : B5, ClsPt P β β' ∧ VSet.inV β.s β.a β.b β.c β.d β'.s β'.a β'.b β'.c β'.d = true
  | Pt.O, _ => ⟨z5, z5, ⟨rfl, rfl⟩, rfl⟩
  | Pt.A x y, o => by
    cases Int.decEq x.num 0 with
    | isTrue h0 =>
      exact ⟨⟨true, false, false, false, false⟩, ⟨true, true, true, true, true⟩,
        Or.inr (Or.inl ⟨zero_eq _ h0, rfl, rfl⟩), rfl⟩
    | isFalse h0 =>
      cases Int.decEq (sub ratR x nQ).num 0 with
      | isTrue h1 =>
        exact ⟨⟨false, true, true, true, true⟩, ⟨false, true, false, false, false⟩,
          Or.inr (Or.inr (Or.inl ⟨LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h1), rfl, rfl⟩)), rfl⟩
      | isFalse h1 =>
        cases Int.decEq (sub ratR x (negQ nQ)).num 0 with
        | isTrue h2 =>
          exact ⟨⟨true, true, true, true, true⟩, ⟨true, false, true, true, true⟩,
            Or.inr (Or.inr (Or.inr ⟨LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h2), rfl, rfl⟩)), rfl⟩
        | isFalse h2 =>
          have nd : ND x := ⟨ne_of_num h0, ne_of_num h1, ne_of_num h2⟩
          obtain ⟨β1, β2, hc, hv⟩ := Assemble3.image_in_V x y o nd
          exact ⟨β1, β2, Or.inl ⟨nd, hc⟩, hv⟩

/-- the points of E[2] ∪ {O}: T_{s,t} = s·T0 + t·T1 -/
def torP (s t : Bool) : Pt :=
  match s, t with
  | false, false => Pt.O
  | true, false => Pt.A zeroQ ratR.zero
  | false, true => Pt.A nQ ratR.zero
  | true, true => Pt.A (negQ nQ) ratR.zero

section gen
variable {R : Type} (K : CRing R)
theorem root1 (e1 e2 e3 : R) : K.mul K.zero K.zero = DescentHomFull.f K e1 e2 e3 e1 := by
  unfold DescentHomFull.f LibRing.sub; lib_ring
theorem root2 (e1 e2 e3 : R) : K.mul K.zero K.zero = DescentHomFull.f K e1 e2 e3 e2 := by
  unfold DescentHomFull.f LibRing.sub; lib_ring
theorem root3 (e1 e2 e3 : R) : K.mul K.zero K.zero = DescentHomFull.f K e1 e2 e3 e3 := by
  unfold DescentHomFull.f LibRing.sub; lib_ring
end gen

theorem on_torP : ∀ s t : Bool, OnPt (torP s t)
  | false, false => trivial
  | true, false => root1 ratR zeroQ nQ (negQ nQ)
  | false, true => root2 ratR zeroQ nQ (negQ nQ)
  | true, true => root3 ratR zeroQ nQ (negQ nQ)

theorem cls_torP : ∀ s t : Bool, ClsPt (torP s t) ⟨s, t, t, t, t⟩ ⟨s, Bool.xor s t, s, s, s⟩
  | false, false => ⟨rfl, rfl⟩
  | true, false => Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | false, true => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | true, true => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

theorem tor_ne_z5 (x : Q) (h : TorCls x z5 z5) : False := by
  rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩
  · exact Bool.noConfusion (congrArg B5.s e)
  · exact Bool.noConfusion (congrArg B5.a e)
  · exact Bool.noConfusion (congrArg B5.s e)

/-- **A point of class 0 is O or has the abscissa of a double.** -/
theorem kernel_pt (R : Pt) (o : OnPt R) (c : ClsPt R z5 z5) :
    R = Pt.O ∨ ∃ x y : Q, R = Pt.A x y ∧ ∃ xq yq w : Q, OnE xq yq ∧
      ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = x := by
  cases R with
  | O => exact Or.inl rfl
  | A x y =>
    right
    refine ⟨x, y, rfl, ?_⟩
    rcases c with ⟨nd, hc⟩ | t
    · obtain ⟨s, r, _, _, ex, exn⟩ := hc
      exact Kernel2.kernel_Q x y s r o (ex.trans (cq0 _)) (exn.trans (cq0 _)) nd.1 nd.2.1
    · exact (tor_ne_z5 x t).elim

/-- **rank E_42486(ℚ) ≤ 3, finite form.** -/
theorem rank_le3 (P1 P2 P3 P4 : Pt) (o1 : OnPt P1) (o2 : OnPt P2) (o3 : OnPt P3) (o4 : OnPt P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      add (sumP c P1 P2 P3 P4) (torP s t) = Pt.O ∨
      ∃ x y : Q, add (sumP c P1 P2 P3 P4) (torP s t) = Pt.A x y ∧ ∃ xq yq w : Q, OnE xq yq ∧
        ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = x := by
  obtain ⟨β1, β1', c1, v1⟩ := cls_exists P1 o1
  obtain ⟨β2, β2', c2, v2⟩ := cls_exists P2 o2
  obtain ⟨β3, β3', c3, v3⟩ := cls_exists P3 o3
  obtain ⟨β4, β4', c4, v4⟩ := cls_exists P4 o4
  obtain ⟨c, hn, s, t, e1, e2⟩ := VLin.dep_V β1 β2 β3 β4 β1' β2' β3' β4' v1 v2 v3 v4
  refine ⟨c, hn, s, t, ?_⟩
  have cS := cls_sumP c P1 P2 P3 P4 o1 o2 o3 o4 β1 β2 β3 β4 β1' β2' β3' β4' c1 c2 c3 c4
  rw [e1, e2] at cS
  have cR := cls_add _ _ _ _ _ _ (on_sumP c P1 P2 P3 P4 o1 o2 o3 o4) (on_torP s t) cS (cls_torP s t)
  rw [xor_self, xor_self] at cR
  exact kernel_pt _ (on_add _ _ (on_sumP c P1 P2 P3 P4 o1 o2 o3 o4) (on_torP s t)) cR

end Rank3Final

#print axioms Rank3Final.on_sel
#print axioms Rank3Final.cls_sel
#print axioms Rank3Final.on_sumP
#print axioms Rank3Final.cls_sumP
#print axioms Rank3Final.cls_exists
#print axioms Rank3Final.root1
#print axioms Rank3Final.root2
#print axioms Rank3Final.root3
#print axioms Rank3Final.on_torP
#print axioms Rank3Final.cls_torP
#print axioms Rank3Final.tor_ne_z5
#print axioms Rank3Final.kernel_pt
#print axioms Rank3Final.rank_le3
