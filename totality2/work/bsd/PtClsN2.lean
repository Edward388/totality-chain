/-
  bsd/PtClsN2.lean — T39 (goal G289f-4f, assembly): the 2-descent class is additive on all of E_n(ℚ), n a rational
  parameter, classes over a certified prime list ps (bsd/PtCls2 fixes n = 42486):
      ClsPtN P β, ClsPtN Q γ  ⇒  ClsPtN (P + Q) (β ⊕ γ)
  given the torsion data D and the three relations δ(Tᵢ) ⊕ δ(Tⱼ) = δ(Tₖ) (TorRel; for n = 42486 by rfl).
    cxor_comm, xorL_comm     commutativity
    TorRel                   the relations between the classes of T0, T1, T2
    tor_yN, x3n_symm         y = 0 on E[2]; the chord abscissa does not depend on the order
    x3_T0N, x3_T1N, x3_T2N   the chord through a point of E[2] is the translate (bsd/ChordTor)
    x_tor_ndN, cls_tor_torN, cls_chord_allN, cls_addN
  Lean 4 core plus bsd/TorClsN12, bsd/ChordSym, bsd/ChordTor, bsd/PtCls2.
-/
import bsd.TorClsN12
import bsd.ChordSym
import bsd.ChordTor
import bsd.PtCls2

namespace PtClsN2
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtAdd PtAddN QDec
  PtClsN TorClsN0 TorClsN12

theorem bxor_comm : ∀ x y : Bool, xor x y = xor y x
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem xorL_comm : ∀ a b : List Bool, xorL a b = xorL b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    show xor x y :: xorL a b = xor y x :: xorL b a
    rw [bxor_comm x y, xorL_comm a b]

theorem cxor_comm (β γ : CL) : cxor β γ = cxor γ β := by
  cases β with
  | mk s b =>
    cases γ with
    | mk t c =>
      show CL.mk (xor s t) (xorL b c) = CL.mk (xor t s) (xorL c b)
      rw [bxor_comm s t, xorL_comm b c]

/-- the relations δ(T0) ⊕ δ(T1) = δ(T2), δ(T0) ⊕ δ(T2) = δ(T1), δ(T1) ⊕ δ(T2) = δ(T0) -/
structure TorRel (n : Q) (ps : List Nat) (D : TorData n ps) : Prop where
  r01a : cxor ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩ ⟨D.kn0, D.bn0⟩ = ⟨D.km0, D.bm0⟩
  r01b : cxor ⟨D.k0n, D.b0n⟩ ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩ = ⟨D.kmn, D.bmn⟩
  r02a : cxor ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩ ⟨D.km0, D.bm0⟩ = ⟨D.kn0, D.bn0⟩
  r02b : cxor ⟨D.k0n, D.b0n⟩ ⟨D.kmn, D.bmn⟩ = ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩
  r12a : cxor ⟨D.kn0, D.bn0⟩ ⟨D.km0, D.bm0⟩ = ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩
  r12b : cxor ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩ ⟨D.kmn, D.bmn⟩ = ⟨D.k0n, D.b0n⟩

theorem tor_yN (n : Q) (ps : List Nat) (D : TorData n ps) (x y : Q) (o : OnEn n x y) (β1 β2 : CL)
    (t : TorClsN n ps D x β1 β2) : y = zeroQ := by
  rcases t with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩
  · subst x; exact ChordSym.on_root1 ratR rat_noZD zeroQ n (negQ n) y o
  · subst x; exact ChordSym.on_root2 ratR rat_noZD zeroQ n (negQ n) y o
  · subst x; exact ChordSym.on_root3 ratR rat_noZD zeroQ n (negQ n) y o

theorem x3n_symm (n x1 y1 x2 y2 : Q) (h : x1 ≠ x2) : x3n n x1 y1 x2 y2 = x3n n x2 y2 x1 y1 := by
  unfold x3n TransQ.slope
  rw [ChordSym.slope_symm ratR x1 y1 x2 y2 _ _ (mul_invQ _ (ChordSym.sub_ne_of_ne x2 x1 (fun e => h e.symm)))
    (mul_invQ _ (ChordSym.sub_ne_of_ne x1 x2 h))]
  exact ChordSym.third_symm ratR _ x1 x2

theorem x3_T0N (n x2 y2 : Q) (o : OnEn n x2 y2) (h : sub ratR x2 zeroQ ≠ zeroQ) :
    x3n n zeroQ zeroQ x2 y2 = TorTrans.xT ratR zeroQ n (negQ n) (invQ (sub ratR x2 zeroQ)) :=
  ChordTor.chord_tor1 ratR zeroQ n (negQ n) x2 y2 _ o (mul_invQ _ h)

theorem x3_T1N (n x2 y2 : Q) (o : OnEn n x2 y2) (h : sub ratR x2 n ≠ zeroQ) :
    x3n n n zeroQ x2 y2 = TorTrans.xT ratR n zeroQ (negQ n) (invQ (sub ratR x2 n)) :=
  ChordTor.chord_tor2 ratR zeroQ n (negQ n) x2 y2 _ o (mul_invQ _ h)

theorem x3_T2N (n x2 y2 : Q) (o : OnEn n x2 y2) (h : sub ratR x2 (negQ n) ≠ zeroQ) :
    x3n n (negQ n) zeroQ x2 y2 = TorTrans.xT ratR (negQ n) zeroQ n (invQ (sub ratR x2 (negQ n))) :=
  ChordTor.chord_tor3 ratR zeroQ n (negQ n) x2 y2 _ o (mul_invQ _ h)

/-- **One point of E[2] on the chord.** -/
theorem x_tor_ndN (n : Q) (ps : List Nat) (hp : posL ps = true) (D : TorData n ps) (x1 y1 x2 y2 : Q)
    (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (β1 β2 γ1 γ2 : CL) (v1 : WF ps γ1) (v2 : WF ps γ2)
    (t1 : TorClsN n ps D x1 β1 β2) (nd2 : NDn n x2) (hc2 : HCc n ps x2 γ1 γ2) :
    NDn n (x3n n x1 y1 x2 y2) ∧ HCc n ps (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2) := by
  have hy1 := tor_yN n ps D x1 y1 o1 β1 β2 t1
  subst hy1
  rcases t1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩
  · subst x1; subst b1; subst b2
    have h0 : sub ratR x2 zeroQ ≠ zeroQ := fun h => nd2.1 ((TransStep.sub0 x2).symm.trans h)
    rw [x3_T0N n x2 y2 o2 h0]
    exact cls_T0N n ps hp D x2 y2 o2 nd2 γ1 γ2 v1 v2 hc2
  · subst x1; subst b1; subst b2
    rw [x3_T1N n x2 y2 o2 nd2.2.1]
    exact cls_T1N n ps hp D x2 y2 o2 nd2 γ1 γ2 v1 v2 hc2
  · subst x1; subst b1; subst b2
    rw [x3_T2N n x2 y2 o2 nd2.2.2]
    exact cls_T2N n ps hp D x2 y2 o2 nd2 γ1 γ2 v1 v2 hc2

theorem n0 (n : Q) : ratR.add (ratR.add n zeroQ) (negQ n) = ratR.add (ratR.add zeroQ n) (negQ n) :=
  PtCls2.g_ba ratR n zeroQ (negQ n)
theorem m0 (n : Q) : ratR.add (ratR.add zeroQ (negQ n)) n = ratR.add (ratR.add zeroQ n) (negQ n) :=
  PtCls2.g_acb ratR zeroQ n (negQ n)
theorem m0' (n : Q) : ratR.add (ratR.add (negQ n) zeroQ) n = ratR.add (ratR.add zeroQ n) (negQ n) :=
  PtCls2.g_cab ratR zeroQ n (negQ n)
theorem nm (n : Q) : ratR.add (ratR.add n (negQ n)) zeroQ = ratR.add (ratR.add zeroQ n) (negQ n) :=
  PtCls2.g_bca ratR zeroQ n (negQ n)
theorem mn (n : Q) : ratR.add (ratR.add (negQ n) n) zeroQ = ratR.add (ratR.add zeroQ n) (negQ n) :=
  PtCls2.g_cba ratR zeroQ n (negQ n)

/-- **Two points of E[2] on the chord.** -/
theorem cls_tor_torN (n : Q) (ps : List Nat) (D : TorData n ps) (R : TorRel n ps D) (x1 y1 x2 y2 : Q)
    (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : CL)
    (t1 : TorClsN n ps D x1 β1 β2) (t2 : TorClsN n ps D x2 γ1 γ2) :
    TorClsN n ps D (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2) := by
  have hy1 := tor_yN n ps D x1 y1 o1 β1 β2 t1
  have hy2 := tor_yN n ps D x2 y2 o2 γ1 γ2 t2
  subst hy1; subst hy2
  unfold x3n TransQ.slope
  rcases t1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ <;>
  rcases t2 with ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ <;>
  subst x1 <;> subst x2 <;> subst b1 <;> subst b2 <;> subst c1 <;> subst c2
  · exact absurd rfl h12
  · exact Or.inr (Or.inr ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ rfl, R.r01a, R.r01b⟩)
  · exact Or.inr (Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ (m0 n), R.r02a, R.r02b⟩)
  · exact Or.inr (Or.inr ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ (n0 n),
      (cxor_comm _ _).trans R.r01a, (cxor_comm _ _).trans R.r01b⟩)
  · exact absurd rfl h12
  · exact Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ (nm n), R.r12a, R.r12b⟩
  · exact Or.inr (Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ (m0' n),
      (cxor_comm _ _).trans R.r02a, (cxor_comm _ _).trans R.r02b⟩)
  · exact Or.inl ⟨ChordSym.third_tor ratR _ _ _ _ _ _ _ _ (mn n),
      (cxor_comm _ _).trans R.r12a, (cxor_comm _ _).trans R.r12b⟩
  · exact absurd rfl h12

/-- the chord case x₁ ≠ x₂ -/
theorem cls_chord_allN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (R : TorRel n ps D) (x1 y1 x2 y2 : Q) (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (h12 : x1 ≠ x2)
    (β1 β2 γ1 γ2 : CL) (c1 : ClsPtN n ps D (Pt.A x1 y1) β1 β2) (c2 : ClsPtN n ps D (Pt.A x2 y2) γ1 γ2) :
    ClsPtN n ps D (addAN n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2) := by
  have hq : qbeq x1 x2 = false := PtCls.qbeq_ne x1 x2 h12
  obtain ⟨w1, w2, c1⟩ := c1
  obtain ⟨v1, v2, c2⟩ := c2
  rcases c1 with ⟨nd1, hc1⟩ | t1 <;> rcases c2 with ⟨nd2, hc2⟩ | t2
  · exact cls_chordN n ps hc hp D x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 w1 w2 v1 v2 nd1 nd2 hc1 hc2
  · unfold addAN; rw [hq]
    show WF ps (cxor β1 γ1) ∧ WF ps (cxor β2 γ2) ∧
      ((NDn n (x3n n x1 y1 x2 y2) ∧ HCc n ps (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2)) ∨
        TorClsN n ps D (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2))
    refine ⟨wf_cxor ps β1 γ1 w1 v1, wf_cxor ps β2 γ2 w2 v2, ?_⟩
    rw [x3n_symm n x1 y1 x2 y2 h12, cxor_comm β1 γ1, cxor_comm β2 γ2]
    exact Or.inl (x_tor_ndN n ps hp D x2 y2 x1 y1 o2 o1 γ1 γ2 β1 β2 w1 w2 t2 nd1 hc1)
  · unfold addAN; rw [hq]
    show WF ps (cxor β1 γ1) ∧ WF ps (cxor β2 γ2) ∧
      ((NDn n (x3n n x1 y1 x2 y2) ∧ HCc n ps (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2)) ∨
        TorClsN n ps D (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2))
    exact ⟨wf_cxor ps β1 γ1 w1 v1, wf_cxor ps β2 γ2 w2 v2,
      Or.inl (x_tor_ndN n ps hp D x1 y1 x2 y2 o1 o2 β1 β2 γ1 γ2 v1 v2 t1 nd2 hc2)⟩
  · unfold addAN; rw [hq]
    show WF ps (cxor β1 γ1) ∧ WF ps (cxor β2 γ2) ∧
      ((NDn n (x3n n x1 y1 x2 y2) ∧ HCc n ps (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2)) ∨
        TorClsN n ps D (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2))
    exact ⟨wf_cxor ps β1 γ1 w1 v1, wf_cxor ps β2 γ2 w2 v2,
      Or.inr (cls_tor_torN n ps D R x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 t1 t2)⟩

/-- **The 2-descent class is additive (general n).** -/
theorem cls_addN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (R : TorRel n ps D) (hn : n ≠ zeroQ) (h0n : ∀ T : Q, sub ratR zeroQ n ≠ ratR.mul T T)
    (hn0 : ∀ T : Q, sub ratR n zeroQ ≠ ratR.mul T T) (hm0 : ∀ T : Q, sub ratR (negQ n) zeroQ ≠ ratR.mul T T) :
    ∀ (P1 P2 : Pt) (β1 β2 γ1 γ2 : CL), OnPtN n P1 → OnPtN n P2 → ClsPtN n ps D P1 β1 β2 →
      ClsPtN n ps D P2 γ1 γ2 → ClsPtN n ps D (addN n P1 P2) (cxor β1 γ1) (cxor β2 γ2)
  | Pt.O, P, β1, β2, γ1, γ2, _, _, c1, c2 => cls_add_ON n ps D P β1 β2 γ1 γ2 c1 c2
  | Pt.A x y, Pt.O, β1, β2, γ1, γ2, _, _, c1, c2 => cls_add_ON' n ps D x y β1 β2 γ1 γ2 c1 c2
  | Pt.A x1 y1, Pt.A x2 y2, β1, β2, γ1, γ2, o1, o2, c1, c2 => by
    show ClsPtN n ps D (addAN n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2)
    cases e : qbeq x1 x2 with
    | false => exact cls_chord_allN n ps hc hp D R x1 y1 x2 y2 o1 o2 (qbeq_false _ _ e) β1 β2 γ1 γ2 c1 c2
    | true =>
      have hx := qbeq_true _ _ e
      subst hx
      cases e2 : qbeq y1 (ratR.neg y2) with
      | true => exact cls_vertN n ps hc hp D hn x1 y1 y2 (qbeq_true _ _ e2) β1 β2 γ1 γ2 c1 c2
      | false => exact cls_dblN n ps hc hp D hn h0n hn0 hm0 x1 y1 y2 o1 o2 (qbeq_false _ _ e2) β1 β2 γ1 γ2 c1 c2

end PtClsN2

#print axioms PtClsN2.bxor_comm
#print axioms PtClsN2.xorL_comm
#print axioms PtClsN2.cxor_comm
#print axioms PtClsN2.tor_yN
#print axioms PtClsN2.x3n_symm
#print axioms PtClsN2.x3_T0N
#print axioms PtClsN2.x3_T1N
#print axioms PtClsN2.x3_T2N
#print axioms PtClsN2.x_tor_ndN
#print axioms PtClsN2.n0
#print axioms PtClsN2.m0
#print axioms PtClsN2.m0'
#print axioms PtClsN2.nm
#print axioms PtClsN2.mn
#print axioms PtClsN2.cls_tor_torN
#print axioms PtClsN2.cls_chord_allN
#print axioms PtClsN2.cls_addN
