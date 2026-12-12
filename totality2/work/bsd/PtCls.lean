/-
  bsd/PtCls.lean — T39 (goal G289e-7b3): 2-descent classes of the points of E_42486 (bsd/PtAdd) and their additivity
  in the cases without a chord through a point of E[2]:
    ClsPt        O has class (0, 0); an affine point has class (β₁, β₂) if it is away from E[2] with that class
                 (HC) or it is a point of E[2] with that class (StepFull.TorCls)
    rescale, cls_eq, same_x    the class of an abscissa is unique
    cls_add_O, cls_add_O'      O + P, P + O
    cls_chord    x₁ ≠ x₂, both points away from E[2]       (StepFull.step_full)
    cls_vert     x₁ = x₂, y₁ = −y₂: the sum O has class β ⊕ β = 0
    cls_dbl      x₁ = x₂, y₁ ≠ −y₂: 2P has class 0 = β ⊕ β   (DblCls)
  Lean 4 core plus bsd/PtAdd, bsd/StepFull, bsd/DblCls.
-/
import bsd.PtAdd
import bsd.StepFull
import bsd.DblCls

namespace PtCls
open DetChain LibRing LibRat QModel QCls B5S TransStep TransStep2 StepFull PtAdd QDec DblCls

section gen
variable {R : Type} (K : CRing R)

theorem rescale (a c s si t : R) (hsi : K.mul s si = K.one) (h : K.mul a (K.mul s s) = K.mul c (K.mul t t)) :
    K.mul a K.one = K.mul c (K.mul (K.mul t si) (K.mul t si)) := by
  calc K.mul a K.one = K.mul a (K.mul (K.mul s si) (K.mul s si)) := by rw [hsi]; lib_ring
    _ = K.mul (K.mul a (K.mul s s)) (K.mul si si) := by lib_ring
    _ = K.mul (K.mul c (K.mul t t)) (K.mul si si) := by rw [h]
    _ = _ := by lib_ring

theorem neg_ne (a : R) (ha : a ≠ K.zero) : K.neg a ≠ K.zero := fun h => ha (by
  calc a = K.neg (K.neg a) := by lib_ring
    _ = K.neg K.zero := by rw [h]
    _ = K.zero := by lib_ring)

theorem ne_neg (hK : NoZD K) (h2 : TrianglePoint.two K K.one ≠ K.zero) (a : R) (ha : a ≠ K.zero) : a ≠ K.neg a := fun h => by
  have e : K.mul (TrianglePoint.two K K.one) a = K.zero := by
    calc K.mul (TrianglePoint.two K K.one) a = K.add a a := by unfold TrianglePoint.two; lib_ring
      _ = K.add a (K.neg a) := by rw [← h]
      _ = K.zero := by lib_ring
  cases hK _ _ e with
  | inl h' => exact h2 h'
  | inr h' => exact ha h'

theorem sub_self_zero (a b : R) (h : a = b) : sub K a b = K.zero := by
  rw [h]; unfold LibRing.sub; lib_ring

end gen

/-- the class of a point (bits of x and of x − n) -/
def ClsPt : Pt → B5 → B5 → Prop
  | Pt.O, β1, β2 => β1 = z5 ∧ β2 = z5
  | Pt.A x _, β1, β2 => (ND x ∧ HC x β1 β2) ∨ TorCls x β1 β2

theorem xor_self (β : B5) : β.xor β = z5 := by
  cases β with
  | mk s a b c d => cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem z5_xor (β : B5) : z5.xor β = β := by
  cases β with
  | mk s a b c d => cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_z5 (β : B5) : β.xor z5 = β := by
  cases β with
  | mk s a b c d => cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- the class of an abscissa is unique -/
theorem cls_eq (x : Q) (β γ : B5) (s t : Q) (hs : s ≠ zeroQ) (e1 : x = ratR.mul (cq β) (ratR.mul s s))
    (e2 : x = ratR.mul (cq γ) (ratR.mul t t)) : β = γ :=
  (bits_of_eq β γ 1 one_ne _
    ((castQ_mul _ _).trans (rescale ratR (cq β) (cq γ) s (invQ s) t (mul_invQ s hs) (e1.symm.trans e2)))).symm

theorem hc_unique (x : Q) (β1 β2 γ1 γ2 : B5) (h1 : HC x β1 β2) (h2 : HC x γ1 γ2) : β1 = γ1 ∧ β2 = γ2 := by
  obtain ⟨s, r, hs, hr, ex, exn⟩ := h1
  obtain ⟨s', r', _, _, ex', exn'⟩ := h2
  exact ⟨cls_eq x β1 γ1 s s' hs ex ex', cls_eq _ β2 γ2 r r' hr exn exn'⟩

theorem n_ne : nQ ≠ zeroQ := Kernel2.nQ_ne
theorem m_ne : negQ nQ ≠ zeroQ := neg_ne ratR nQ n_ne
theorem n_ne_m : nQ ≠ negQ nQ := ne_neg ratR rat_noZD Kernel2.two_one_ne nQ n_ne

theorem tor_unique (x : Q) (β1 β2 γ1 γ2 : B5) (h1 : TorCls x β1 β2) (h2 : TorCls x γ1 γ2) :
    β1 = γ1 ∧ β2 = γ2 := by
  rcases h1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ <;>
  rcases h2 with ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩
  · exact absurd (e'.symm.trans e).symm (fun h => n_ne h.symm)
  · exact absurd (e'.symm.trans e).symm (fun h => m_ne h.symm)
  · exact absurd (e.symm.trans e') n_ne
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩
  · exact absurd (e.symm.trans e') n_ne_m
  · exact absurd (e.symm.trans e') m_ne
  · exact absurd (e'.symm.trans e) n_ne_m
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩

theorem nd_tor (x : Q) (β1 β2 : B5) (nd : ND x) (h : TorCls x β1 β2) : False := by
  rcases h with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩
  · exact nd.1 e
  · exact nd.2.1 (sub_self_zero ratR x nQ e)
  · exact nd.2.2 (sub_self_zero ratR x (negQ nQ) e)

/-- two classes of the same abscissa agree -/
theorem same_x (x : Q) (β1 β2 γ1 γ2 : B5) (c1 : (ND x ∧ HC x β1 β2) ∨ TorCls x β1 β2)
    (c2 : (ND x ∧ HC x γ1 γ2) ∨ TorCls x γ1 γ2) : β1 = γ1 ∧ β2 = γ2 := by
  rcases c1 with ⟨nd, h1⟩ | t1 <;> rcases c2 with ⟨nd', h2⟩ | t2
  · exact hc_unique x β1 β2 γ1 γ2 h1 h2
  · exact (nd_tor x γ1 γ2 nd t2).elim
  · exact (nd_tor x β1 β2 nd' t1).elim
  · exact tor_unique x β1 β2 γ1 γ2 t1 t2

theorem cls_add_O (P : Pt) (β1 β2 γ1 γ2 : B5) (c1 : ClsPt Pt.O β1 β2) (c2 : ClsPt P γ1 γ2) :
    ClsPt (add Pt.O P) (β1.xor γ1) (β2.xor γ2) := by
  obtain ⟨e1, e2⟩ := c1
  rw [e1, e2, z5_xor, z5_xor]
  exact c2

theorem cls_add_O' (x y : Q) (β1 β2 γ1 γ2 : B5) (c1 : ClsPt (Pt.A x y) β1 β2) (c2 : ClsPt Pt.O γ1 γ2) :
    ClsPt (add (Pt.A x y) Pt.O) (β1.xor γ1) (β2.xor γ2) := by
  obtain ⟨e1, e2⟩ := c2
  rw [e1, e2, xor_z5, xor_z5]
  exact c1

theorem qbeq_ne (a b : Q) (h : a ≠ b) : qbeq a b = false := by
  cases e : qbeq a b with
  | false => rfl
  | true => exact absurd (qbeq_true a b e) h

/-- **Chord between two points away from E[2].** -/
theorem cls_chord (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : B5)
    (nd1 : ND x1) (nd2 : ND x2) (hc1 : HC x1 β1 β2) (hc2 : HC x2 γ1 γ2) :
    ClsPt (addA x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2) := by
  unfold addA
  cases e : qbeq x1 x2 with
  | true => exact absurd (qbeq_true x1 x2 e) h12
  | false =>
    cases step_full x1 y1 x2 y2 o1 o2 h12 β1 β2 γ1 γ2 hc1 hc2 nd1 nd2 with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h

/-- **Vertical pair: the sum O.** -/
theorem cls_vert (x y1 y2 : Q) (hy : y1 = ratR.neg y2) (β1 β2 γ1 γ2 : B5)
    (c1 : ClsPt (Pt.A x y1) β1 β2) (c2 : ClsPt (Pt.A x y2) γ1 γ2) :
    ClsPt (addA x y1 x y2) (β1.xor γ1) (β2.xor γ2) := by
  obtain ⟨e1, e2⟩ := same_x x β1 β2 γ1 γ2 c1 c2
  unfold addA
  rw [qbeq_self x]
  cases e : qbeq y1 (ratR.neg y2) with
  | false => exact absurd hy (qbeq_false _ _ e)
  | true =>
    show β1.xor γ1 = z5 ∧ β2.xor γ2 = z5
    rw [← e1, ← e2]
    exact ⟨xor_self β1, xor_self β2⟩

/-- **Tangent: 2P has class 0.** -/
theorem cls_dbl (x y1 y2 : Q) (o1 : OnE x y1) (o2 : OnE x y2) (hne : y1 ≠ ratR.neg y2) (β1 β2 γ1 γ2 : B5)
    (c1 : ClsPt (Pt.A x y1) β1 β2) (c2 : ClsPt (Pt.A x y2) γ1 γ2) :
    ClsPt (addA x y1 x y2) (β1.xor γ1) (β2.xor γ2) := by
  obtain ⟨e1, e2⟩ := same_x x β1 β2 γ1 γ2 c1 c2
  have d := dbl_nd_cls x y1 _ o1 (dbl_w x y1 y2 o1 o2 hne)
  unfold addA
  rw [qbeq_self x, qbeq_ne y1 (ratR.neg y2) hne]
  show (ND (dblX x y1) ∧ HC (dblX x y1) (β1.xor γ1) (β2.xor γ2)) ∨ TorCls (dblX x y1) (β1.xor γ1) (β2.xor γ2)
  rw [← e1, ← e2, xor_self β1, xor_self β2]
  exact Or.inl d

end PtCls

#print axioms PtCls.rescale
#print axioms PtCls.neg_ne
#print axioms PtCls.ne_neg
#print axioms PtCls.sub_self_zero
#print axioms PtCls.xor_self
#print axioms PtCls.z5_xor
#print axioms PtCls.xor_z5
#print axioms PtCls.cls_eq
#print axioms PtCls.hc_unique
#print axioms PtCls.n_ne
#print axioms PtCls.m_ne
#print axioms PtCls.n_ne_m
#print axioms PtCls.tor_unique
#print axioms PtCls.nd_tor
#print axioms PtCls.same_x
#print axioms PtCls.cls_add_O
#print axioms PtCls.cls_add_O'
#print axioms PtCls.qbeq_ne
#print axioms PtCls.cls_chord
#print axioms PtCls.cls_vert
#print axioms PtCls.cls_dbl
