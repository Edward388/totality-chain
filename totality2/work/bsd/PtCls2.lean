/-
  bsd/PtCls2.lean — T39 (goal G289e-7b3): the 2-descent class is additive on all of E_42486(ℚ):
      ClsPt P β, ClsPt Q γ  ⇒  ClsPt (P + Q) (β ⊕ γ)
  for the chord–tangent sum of bsd/PtAdd.  The cases not in bsd/PtCls are chords through points of E[2]:
  one point of E[2] (bsd/ChordTor, bsd/TorCls0, bsd/TorCls12, with bsd/ChordSym.x3_symm for the order) and two
  points of E[2] (the third one, bsd/ChordSym.third_tor).
    xor_comm        β ⊕ γ = γ ⊕ β
    x_tor_nd        P₁ ∈ E[2], P₂ away from E[2], x₁ ≠ x₂: the chord abscissa is away from E[2] with class β ⊕ γ
    cls_tor_tor     P₁, P₂ ∈ E[2], x₁ ≠ x₂
    cls_add         the additivity
  Lean 4 core plus bsd/PtCls, bsd/ChordSym, bsd/ChordTor, bsd/TorCls12.
-/
import bsd.PtCls
import bsd.ChordSym
import bsd.ChordTor
import bsd.TorCls12

namespace PtCls2
open DetChain LibRing LibRat QModel QCls B5S TransStep TransStep2 StepFull PtAdd QDec DblCls PtCls

theorem bxor_comm : ∀ x y : Bool, Bool.xor x y = Bool.xor y x := by
  intro x y; cases x <;> cases y <;> rfl

theorem xor_comm (a b : B5) : a.xor b = b.xor a := by
  cases a with
  | mk s1 a1 b1 c1 d1 =>
    cases b with
    | mk s2 a2 b2 c2 d2 =>
      show B5.mk (Bool.xor s1 s2) (Bool.xor a1 a2) (Bool.xor b1 b2) (Bool.xor c1 c2) (Bool.xor d1 d2)
        = B5.mk (Bool.xor s2 s1) (Bool.xor a2 a1) (Bool.xor b2 b1) (Bool.xor c2 c1) (Bool.xor d2 d1)
      rw [bxor_comm s1 s2, bxor_comm a1 a2, bxor_comm b1 b2, bxor_comm c1 c2, bxor_comm d1 d2]

/-- **One point of E[2] on the chord.** -/
theorem x_tor_nd (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : B5)
    (t1 : TorCls x1 β1 β2) (nd2 : ND x2) (hc2 : HC x2 γ1 γ2) :
    ND (TransQ.x3 x1 y1 x2 y2) ∧ HC (TransQ.x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2) := by
  have hy1 := ChordSym.tor_y x1 y1 o1 β1 β2 t1
  subst hy1
  rcases t1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩
  · subst e; subst b1; subst b2
    have h0 : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd2.1 ((sub0 x2).symm.trans h)
    rw [ChordTor.x3_T0 x2 y2 o2 h0]
    exact TorCls0.cls_T0 x2 y2 o2 nd2 γ1 γ2 hc2
  · subst e; subst b1; subst b2
    rw [ChordTor.x3_T1 x2 y2 o2 nd2.2.1]
    exact TorCls12.cls_T1 x2 y2 o2 nd2 γ1 γ2 hc2
  · subst e; subst b1; subst b2
    rw [ChordTor.x3_T2 x2 y2 o2 nd2.2.2]
    exact TorCls12.cls_T2 x2 y2 o2 nd2 γ1 γ2 hc2

section gen
variable {R : Type} (K : CRing R)
theorem g_ba (a b c : R) : K.add (K.add a b) c = K.add (K.add b a) c := by lib_ring
theorem g_acb (a b c : R) : K.add (K.add a c) b = K.add (K.add a b) c := by lib_ring
theorem g_cab (a b c : R) : K.add (K.add c a) b = K.add (K.add a b) c := by lib_ring
theorem g_bca (a b c : R) : K.add (K.add b c) a = K.add (K.add a b) c := by lib_ring
theorem g_cba (a b c : R) : K.add (K.add c b) a = K.add (K.add a b) c := by lib_ring
end gen

theorem n0 : ratR.add (ratR.add nQ zeroQ) (negQ nQ) = ratR.add (ratR.add zeroQ nQ) (negQ nQ) :=
  g_ba ratR nQ zeroQ (negQ nQ)
theorem m0 : ratR.add (ratR.add zeroQ (negQ nQ)) nQ = ratR.add (ratR.add zeroQ nQ) (negQ nQ) :=
  g_acb ratR zeroQ nQ (negQ nQ)
theorem m0' : ratR.add (ratR.add (negQ nQ) zeroQ) nQ = ratR.add (ratR.add zeroQ nQ) (negQ nQ) :=
  g_cab ratR zeroQ nQ (negQ nQ)
theorem nm : ratR.add (ratR.add nQ (negQ nQ)) zeroQ = ratR.add (ratR.add zeroQ nQ) (negQ nQ) :=
  g_bca ratR zeroQ nQ (negQ nQ)
theorem mn : ratR.add (ratR.add (negQ nQ) nQ) zeroQ = ratR.add (ratR.add zeroQ nQ) (negQ nQ) :=
  g_cba ratR zeroQ nQ (negQ nQ)

/-- **Two points of E[2] on the chord.** -/
theorem cls_tor_tor (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : B5)
    (t1 : TorCls x1 β1 β2) (t2 : TorCls x2 γ1 γ2) :
    TorCls (TransQ.x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2) := by
  have hy1 := ChordSym.tor_y x1 y1 o1 β1 β2 t1
  have hy2 := ChordSym.tor_y x2 y2 o2 γ1 γ2 t2
  subst hy1; subst hy2
  unfold TransQ.x3 TransQ.slope
  rcases t1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ <;>
  rcases t2 with ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ <;>
  subst e <;> subst e' <;> subst b1 <;> subst b2 <;> subst c1 <;> subst c2
  · exact absurd rfl h12
  · exact Or.inr (Or.inr ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ m0, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ n0, rfl, rfl⟩)
  · exact absurd rfl h12
  · exact Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ nm, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ m0', rfl, rfl⟩)
  · exact Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ mn, rfl, rfl⟩
  · exact absurd rfl h12

/-- the chord case x₁ ≠ x₂ -/
theorem cls_chord_all (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : B5)
    (c1 : ClsPt (Pt.A x1 y1) β1 β2) (c2 : ClsPt (Pt.A x2 y2) γ1 γ2) :
    ClsPt (addA x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2) := by
  have hq : qbeq x1 x2 = false := qbeq_ne x1 x2 h12
  rcases c1 with ⟨nd1, hc1⟩ | t1 <;> rcases c2 with ⟨nd2, hc2⟩ | t2
  · exact cls_chord x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 nd1 nd2 hc1 hc2
  · unfold addA; rw [hq]
    show (ND (TransQ.x3 x1 y1 x2 y2) ∧ HC (TransQ.x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2)) ∨
      TorCls (TransQ.x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2)
    rw [ChordSym.x3_symm x1 y1 x2 y2 h12, xor_comm β1 γ1, xor_comm β2 γ2]
    exact Or.inl (x_tor_nd x2 y2 x1 y1 o2 o1 (fun e => h12 e.symm) γ1 γ2 β1 β2 t2 nd1 hc1)
  · unfold addA; rw [hq]
    exact Or.inl (x_tor_nd x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 t1 nd2 hc2)
  · unfold addA; rw [hq]
    exact Or.inr (cls_tor_tor x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 t1 t2)

/-- **The 2-descent class is additive.** -/
theorem cls_add : ∀ (P1 P2 : Pt) (β1 β2 γ1 γ2 : B5), OnPt P1 → OnPt P2 → ClsPt P1 β1 β2 → ClsPt P2 γ1 γ2 →
    ClsPt (add P1 P2) (β1.xor γ1) (β2.xor γ2)
  | Pt.O, P, β1, β2, γ1, γ2, _, _, c1, c2 => cls_add_O P β1 β2 γ1 γ2 c1 c2
  | Pt.A x y, Pt.O, β1, β2, γ1, γ2, _, _, c1, c2 => cls_add_O' x y β1 β2 γ1 γ2 c1 c2
  | Pt.A x1 y1, Pt.A x2 y2, β1, β2, γ1, γ2, o1, o2, c1, c2 => by
    show ClsPt (addA x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2)
    cases e : qbeq x1 x2 with
    | false => exact cls_chord_all x1 y1 x2 y2 o1 o2 (qbeq_false _ _ e) β1 β2 γ1 γ2 c1 c2
    | true =>
      have hx := qbeq_true _ _ e
      subst hx
      cases e2 : qbeq y1 (ratR.neg y2) with
      | true => exact cls_vert x1 y1 y2 (qbeq_true _ _ e2) β1 β2 γ1 γ2 c1 c2
      | false => exact cls_dbl x1 y1 y2 o1 o2 (qbeq_false _ _ e2) β1 β2 γ1 γ2 c1 c2

end PtCls2

#print axioms PtCls2.bxor_comm
#print axioms PtCls2.xor_comm
#print axioms PtCls2.x_tor_nd
#print axioms PtCls2.g_ba
#print axioms PtCls2.g_acb
#print axioms PtCls2.g_cab
#print axioms PtCls2.g_bca
#print axioms PtCls2.g_cba
#print axioms PtCls2.n0
#print axioms PtCls2.m0
#print axioms PtCls2.m0'
#print axioms PtCls2.nm
#print axioms PtCls2.mn
#print axioms PtCls2.cls_tor_tor
#print axioms PtCls2.cls_chord_all
#print axioms PtCls2.cls_add
