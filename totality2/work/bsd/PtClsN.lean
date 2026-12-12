/-
  bsd/PtClsN.lean — T39 (goal G289f-4e): the 2-descent class of a point of E_n (n a rational parameter, classes over a
  certified prime list ps) and its additivity in the cases without a chord through E[2]: O, vertical pairs, tangents,
  and chords between points away from E[2] (bsd/PtCls fixes n = 42486).
    CL, cxor, zc, WF      classes (sign, bit list), xor, the trivial class, length condition
    TorClsN               the classes of the points of E[2], from the data StepN.TorData
    ClsPtN                the class of a point
    cls_eqN, hc_uniqueN, tor_uniqueN, same_xN     uniqueness
    cls_add_ON, cls_add_ON', cls_chordN, cls_vertN, cls_dblN   additivity in these cases
  Lean 4 core plus bsd/StepN, bsd/DblClsN, bsd/PtCls.
-/
import bsd.StepN
import bsd.DblClsN
import bsd.PtCls

namespace PtClsN
open DetChain LibRing LibRat QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL PtAdd PtAddN QDec StepN DblClsN

structure CL where
  s : Bool
  b : List Bool

def cxor (c d : CL) : CL := ⟨xor c.s d.s, xorL c.b d.b⟩

def zc (ps : List Nat) : CL := ⟨false, zL ps⟩

def WF (ps : List Nat) (c : CL) : Prop := c.b.length = ps.length

def HCc (n : Q) (ps : List Nat) (x : Q) (β1 β2 : CL) : Prop := HCn n ps x β1.s β1.b β2.s β2.b

/-- classes of the points (0,0), (n,0), (−n,0) -/
def TorClsN (n : Q) (ps : List Nat) (D : TorData n ps) (x : Q) (β1 β2 : CL) : Prop :=
  (x = zeroQ ∧ β1 = ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩ ∧ β2 = ⟨D.k0n, D.b0n⟩) ∨
  (x = n ∧ β1 = ⟨D.kn0, D.bn0⟩ ∧ β2 = ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩) ∨
  (x = negQ n ∧ β1 = ⟨D.km0, D.bm0⟩ ∧ β2 = ⟨D.kmn, D.bmn⟩)

def ClsPtN (n : Q) (ps : List Nat) (D : TorData n ps) : Pt → CL → CL → Prop
  | Pt.O, β1, β2 => β1 = zc ps ∧ β2 = zc ps
  | Pt.A x _, β1, β2 => WF ps β1 ∧ WF ps β2 ∧ ((NDn n x ∧ HCc n ps x β1 β2) ∨ TorClsN n ps D x β1 β2)

/-! ## Bit-list algebra -/

theorem bxor_self : ∀ a : Bool, xor a a = false
  | true => rfl
  | false => rfl

theorem bxor_f : ∀ a : Bool, xor false a = a
  | true => rfl
  | false => rfl

theorem bxor_f' : ∀ a : Bool, xor a false = a
  | true => rfl
  | false => rfl

theorem bsolve : ∀ a b : Bool, xor (xor a b) b = a
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem bsolve2 : ∀ a b : Bool, xor (xor a b) a = b
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

theorem xorL_self : ∀ (ps : List Nat) (b : List Bool), b.length = ps.length → xorL b b = zL ps
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: ps, a :: b, h => by
    show xor a a :: xorL b b = false :: zL ps
    rw [bxor_self a, xorL_self ps b (Nat.succ.inj h)]

theorem zL_xorL : ∀ (ps : List Nat) (b : List Bool), b.length = ps.length → xorL (zL ps) b = b
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: ps, a :: b, h => by
    show xor false a :: xorL (zL ps) b = a :: b
    rw [bxor_f a, zL_xorL ps b (Nat.succ.inj h)]

theorem xorL_zL : ∀ (ps : List Nat) (b : List Bool), b.length = ps.length → xorL b (zL ps) = b
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: ps, a :: b, h => by
    show xor a false :: xorL b (zL ps) = a :: b
    rw [bxor_f' a, xorL_zL ps b (Nat.succ.inj h)]

theorem lsolve : ∀ a b : List Bool, a.length = b.length → xorL (xorL a b) b = a
  | [], _, _ => rfl
  | _ :: _, [], h => Nat.noConfusion h
  | x :: a, y :: b, h => by
    show xor (xor x y) y :: xorL (xorL a b) b = x :: a
    rw [bsolve x y, lsolve a b (Nat.succ.inj h)]

theorem lsolve2 : ∀ a b : List Bool, a.length = b.length → xorL (xorL a b) a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | x :: a, y :: b, h => by
    show xor (xor x y) x :: xorL (xorL a b) a = y :: b
    rw [bsolve2 x y, lsolve2 a b (Nat.succ.inj h)]

theorem cxor_self (ps : List Nat) (β : CL) (h : WF ps β) : cxor β β = zc ps := by
  cases β with
  | mk s b =>
    show CL.mk (xor s s) (xorL b b) = CL.mk false (zL ps)
    rw [bxor_self s, xorL_self ps b h]

theorem zc_cxor (ps : List Nat) (β : CL) (h : WF ps β) : cxor (zc ps) β = β := by
  cases β with
  | mk s b =>
    show CL.mk (xor false s) (xorL (zL ps) b) = CL.mk s b
    rw [bxor_f s, zL_xorL ps b h]

theorem cxor_zc (ps : List Nat) (β : CL) (h : WF ps β) : cxor β (zc ps) = β := by
  cases β with
  | mk s b =>
    show CL.mk (xor s false) (xorL b (zL ps)) = CL.mk s b
    rw [bxor_f' s, xorL_zL ps b h]

theorem wf_cxor (ps : List Nat) (β γ : CL) (h1 : WF ps β) (h2 : WF ps γ) : WF ps (cxor β γ) :=
  xorL_lenL ps β.b γ.b h1 h2

theorem wf_zc (ps : List Nat) : WF ps (zc ps) := zL_len ps

theorem wf_of (n : Q) (ps : List Nat) (D : TorData n ps) : ∀ (P : Pt) (β1 β2 : CL), ClsPtN n ps D P β1 β2 →
    WF ps β1 ∧ WF ps β2
  | Pt.O, b1, b2, c => by
    obtain ⟨e1, e2⟩ := c
    rw [e1, e2]
    exact ⟨wf_zc ps, wf_zc ps⟩
  | Pt.A _ _, _, _, c => by
    obtain ⟨w1, w2, _⟩ := c
    exact ⟨w1, w2⟩

/-! ## Uniqueness -/

theorem cls_eqN (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (x : Q) (β γ : CL) (hβ : WF ps β)
    (hγ : WF ps γ) (s t : Q) (hs : s ≠ zeroQ) (e1 : x = ratR.mul (cqL ps β.s β.b) (ratR.mul s s))
    (e2 : x = ratR.mul (cqL ps γ.s γ.b) (ratR.mul t t)) : β = γ := by
  cases β with
  | mk s1 b1 =>
    cases γ with
    | mk s2 b2 =>
      obtain ⟨d1, d2⟩ := bits_of_eqL ps hc hp s1 s2 b1 b2 hβ hγ 1 TransStep2.one_ne _
        ((castQ_mul _ _).trans (PtCls.rescale ratR (cqL ps s1 b1) (cqL ps s2 b2) s (invQ s) t (mul_invQ s hs)
          (e1.symm.trans e2)))
      rw [← d1, ← d2]

theorem hc_uniqueN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (x : Q) (β1 β2 γ1 γ2 : CL)
    (w1 : WF ps β1) (w2 : WF ps β2) (v1 : WF ps γ1) (v2 : WF ps γ2) (h1 : HCc n ps x β1 β2) (h2 : HCc n ps x γ1 γ2) :
    β1 = γ1 ∧ β2 = γ2 := by
  obtain ⟨s, r, hs, hr, ex, exn⟩ := h1
  obtain ⟨s', r', _, _, ex', exn'⟩ := h2
  exact ⟨cls_eqN ps hc hp x β1 γ1 w1 v1 s s' hs ex ex', cls_eqN ps hc hp _ β2 γ2 w2 v2 r r' hr exn exn'⟩

theorem tor_uniqueN (n : Q) (ps : List Nat) (D : TorData n ps) (hn : n ≠ zeroQ) (x : Q) (β1 β2 γ1 γ2 : CL)
    (h1 : TorClsN n ps D x β1 β2) (h2 : TorClsN n ps D x γ1 γ2) : β1 = γ1 ∧ β2 = γ2 := by
  have m_ne : negQ n ≠ zeroQ := PtCls.neg_ne ratR n hn
  have n_ne_m : n ≠ negQ n := PtCls.ne_neg ratR rat_noZD Kernel2.two_one_ne n hn
  rcases h1 with ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ | ⟨e, b1, b2⟩ <;>
  rcases h2 with ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩ | ⟨e', c1, c2⟩
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩
  · exact absurd (e'.symm.trans e).symm (fun h => hn h.symm)
  · exact absurd (e'.symm.trans e).symm (fun h => m_ne h.symm)
  · exact absurd (e.symm.trans e') hn
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩
  · exact absurd (e.symm.trans e') n_ne_m
  · exact absurd (e.symm.trans e') m_ne
  · exact absurd (e'.symm.trans e) n_ne_m
  · exact ⟨b1.trans c1.symm, b2.trans c2.symm⟩

theorem nd_torN (n : Q) (ps : List Nat) (D : TorData n ps) (x : Q) (β1 β2 : CL) (nd : NDn n x)
    (h : TorClsN n ps D x β1 β2) : False := by
  rcases h with ⟨e, _, _⟩ | ⟨e, _, _⟩ | ⟨e, _, _⟩
  · exact nd.1 e
  · exact nd.2.1 (PtCls.sub_self_zero ratR x n e)
  · exact nd.2.2 (PtCls.sub_self_zero ratR x (negQ n) e)

theorem same_xN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (hn : n ≠ zeroQ) (x y y' : Q) (β1 β2 γ1 γ2 : CL) (c1 : ClsPtN n ps D (Pt.A x y) β1 β2)
    (c2 : ClsPtN n ps D (Pt.A x y') γ1 γ2) : β1 = γ1 ∧ β2 = γ2 := by
  obtain ⟨w1, w2, c1⟩ := c1
  obtain ⟨v1, v2, c2⟩ := c2
  rcases c1 with ⟨nd, h1⟩ | t1 <;> rcases c2 with ⟨nd', h2⟩ | t2
  · exact hc_uniqueN n ps hc hp x β1 β2 γ1 γ2 w1 w2 v1 v2 h1 h2
  · exact (nd_torN n ps D x γ1 γ2 nd t2).elim
  · exact (nd_torN n ps D x β1 β2 nd' t1).elim
  · exact tor_uniqueN n ps D hn x β1 β2 γ1 γ2 t1 t2

/-! ## Additivity: O, vertical, tangent, chord away from E[2] -/

theorem cls_add_ON (n : Q) (ps : List Nat) (D : TorData n ps) (P : Pt) (β1 β2 γ1 γ2 : CL)
    (c1 : ClsPtN n ps D Pt.O β1 β2) (c2 : ClsPtN n ps D P γ1 γ2) :
    ClsPtN n ps D (addN n Pt.O P) (cxor β1 γ1) (cxor β2 γ2) := by
  obtain ⟨v1, v2⟩ := wf_of n ps D P γ1 γ2 c2
  obtain ⟨e1, e2⟩ := c1
  rw [e1, e2, zc_cxor ps γ1 v1, zc_cxor ps γ2 v2]
  exact c2

theorem cls_add_ON' (n : Q) (ps : List Nat) (D : TorData n ps) (x y : Q) (β1 β2 γ1 γ2 : CL)
    (c1 : ClsPtN n ps D (Pt.A x y) β1 β2) (c2 : ClsPtN n ps D Pt.O γ1 γ2) :
    ClsPtN n ps D (addN n (Pt.A x y) Pt.O) (cxor β1 γ1) (cxor β2 γ2) := by
  obtain ⟨w1, w2⟩ := wf_of n ps D _ β1 β2 c1
  obtain ⟨e1, e2⟩ := c2
  rw [e1, e2, cxor_zc ps β1 w1, cxor_zc ps β2 w2]
  exact c1

/-- **Vertical pair: the sum O.** -/
theorem cls_vertN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (hn : n ≠ zeroQ) (x y1 y2 : Q) (hy : y1 = ratR.neg y2) (β1 β2 γ1 γ2 : CL)
    (c1 : ClsPtN n ps D (Pt.A x y1) β1 β2) (c2 : ClsPtN n ps D (Pt.A x y2) γ1 γ2) :
    ClsPtN n ps D (addAN n x y1 x y2) (cxor β1 γ1) (cxor β2 γ2) := by
  obtain ⟨w1, w2⟩ := wf_of n ps D _ β1 β2 c1
  obtain ⟨e1, e2⟩ := same_xN n ps hc hp D hn x y1 y2 β1 β2 γ1 γ2 c1 c2
  unfold addAN
  rw [qbeq_self x]
  cases e : qbeq y1 (ratR.neg y2) with
  | false => exact absurd hy (qbeq_false _ _ e)
  | true =>
    show cxor β1 γ1 = zc ps ∧ cxor β2 γ2 = zc ps
    rw [← e1, ← e2]
    exact ⟨cxor_self ps β1 w1, cxor_self ps β2 w2⟩

/-- **Tangent: 2P has class 0.** -/
theorem cls_dblN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (hn : n ≠ zeroQ) (h0n : ∀ T : Q, sub ratR zeroQ n ≠ ratR.mul T T) (hn0 : ∀ T : Q, sub ratR n zeroQ ≠ ratR.mul T T)
    (hm0 : ∀ T : Q, sub ratR (negQ n) zeroQ ≠ ratR.mul T T)
    (x y1 y2 : Q) (o1 : OnEn n x y1) (o2 : OnEn n x y2) (hne : y1 ≠ ratR.neg y2) (β1 β2 γ1 γ2 : CL)
    (c1 : ClsPtN n ps D (Pt.A x y1) β1 β2) (c2 : ClsPtN n ps D (Pt.A x y2) γ1 γ2) :
    ClsPtN n ps D (addAN n x y1 x y2) (cxor β1 γ1) (cxor β2 γ2) := by
  obtain ⟨w1, w2⟩ := wf_of n ps D _ β1 β2 c1
  obtain ⟨e1, e2⟩ := same_xN n ps hc hp D hn x y1 y2 β1 β2 γ1 γ2 c1 c2
  have d := dbl_nd_clsN n ps x y1 _ o1 (dbl_wn n x y1 y2 o1 o2 hne) h0n hn0 hm0
  unfold addAN
  rw [qbeq_self x, PtCls.qbeq_ne y1 (ratR.neg y2) hne]
  show WF ps (cxor β1 γ1) ∧ WF ps (cxor β2 γ2) ∧
    ((NDn n (dblXn n x y1) ∧ HCc n ps (dblXn n x y1) (cxor β1 γ1) (cxor β2 γ2)) ∨
      TorClsN n ps D (dblXn n x y1) (cxor β1 γ1) (cxor β2 γ2))
  rw [← e1, ← e2, cxor_self ps β1 w1, cxor_self ps β2 w2]
  exact ⟨wf_zc ps, wf_zc ps, Or.inl d⟩

/-- **Chord between two points away from E[2].** -/
theorem cls_chordN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (x1 y1 x2 y2 : Q) (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (h12 : x1 ≠ x2) (β1 β2 γ1 γ2 : CL)
    (w1 : WF ps β1) (w2 : WF ps β2) (v1 : WF ps γ1) (v2 : WF ps γ2)
    (nd1 : NDn n x1) (nd2 : NDn n x2) (hc1 : HCc n ps x1 β1 β2) (hc2 : HCc n ps x2 γ1 γ2) :
    ClsPtN n ps D (addAN n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2) := by
  unfold addAN
  cases e : qbeq x1 x2 with
  | true => exact absurd (qbeq_true x1 x2 e) h12
  | false =>
    show WF ps (cxor β1 γ1) ∧ WF ps (cxor β2 γ2) ∧
      ((NDn n (x3n n x1 y1 x2 y2) ∧ HCc n ps (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2)) ∨
        TorClsN n ps D (x3n n x1 y1 x2 y2) (cxor β1 γ1) (cxor β2 γ2))
    refine ⟨wf_cxor ps β1 γ1 w1 v1, wf_cxor ps β2 γ2 w2 v2, ?_⟩
    obtain ⟨s1, b1⟩ := β1
    obtain ⟨s2, b2⟩ := β2
    obtain ⟨t1, c1⟩ := γ1
    obtain ⟨t2, c2⟩ := γ2
    have l1 : (xorL b1 c1).length = (xorL b2 c2).length :=
      (xorL_lenL ps b1 c1 w1 v1).trans (xorL_lenL ps b2 c2 w2 v2).symm
    rcases stepN n ps hc hp D x1 y1 x2 y2 o1 o2 h12 s1 s2 t1 t2 b1 b2 c1 c2 w1 w2 v1 v2 hc1 hc2 nd1 nd2 with
      h | ⟨hz, ⟨d2s, d2b⟩, ⟨ds, db⟩⟩ | ⟨hz, ⟨d1s, d1b⟩, ⟨ds, db⟩⟩ | ⟨hz, ⟨d1s, d1b⟩, ⟨d2s, d2b⟩⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨hz, ?_, ?_⟩)
      · show CL.mk (xor s1 t1) (xorL b1 c1) = CL.mk (xor D.k0m D.k0n) (xorL D.b0m D.b0n)
        rw [← ds, ← d2s, ← db, ← d2b, bsolve, lsolve _ _ l1]
      · show CL.mk (xor s2 t2) (xorL b2 c2) = CL.mk D.k0n D.b0n
        rw [d2s, d2b]
    · refine Or.inr (Or.inr (Or.inl ⟨hz, ?_, ?_⟩))
      · show CL.mk (xor s1 t1) (xorL b1 c1) = CL.mk D.kn0 D.bn0
        rw [d1s, d1b]
      · show CL.mk (xor s2 t2) (xorL b2 c2) = CL.mk (xor D.knm D.kn0) (xorL D.bnm D.bn0)
        rw [← ds, ← d1s, ← db, ← d1b, bsolve2, lsolve2 _ _ l1]
    · refine Or.inr (Or.inr (Or.inr ⟨hz, ?_, ?_⟩))
      · show CL.mk (xor s1 t1) (xorL b1 c1) = CL.mk D.km0 D.bm0
        rw [d1s, d1b]
      · show CL.mk (xor s2 t2) (xorL b2 c2) = CL.mk D.kmn D.bmn
        rw [d2s, d2b]

end PtClsN

#print axioms PtClsN.bxor_self
#print axioms PtClsN.bxor_f
#print axioms PtClsN.bxor_f'
#print axioms PtClsN.bsolve
#print axioms PtClsN.bsolve2
#print axioms PtClsN.xorL_self
#print axioms PtClsN.zL_xorL
#print axioms PtClsN.xorL_zL
#print axioms PtClsN.lsolve
#print axioms PtClsN.lsolve2
#print axioms PtClsN.cxor_self
#print axioms PtClsN.zc_cxor
#print axioms PtClsN.cxor_zc
#print axioms PtClsN.wf_cxor
#print axioms PtClsN.wf_zc
#print axioms PtClsN.wf_of
#print axioms PtClsN.cls_eqN
#print axioms PtClsN.hc_uniqueN
#print axioms PtClsN.tor_uniqueN
#print axioms PtClsN.nd_torN
#print axioms PtClsN.same_xN
#print axioms PtClsN.cls_add_ON
#print axioms PtClsN.cls_add_ON'
#print axioms PtClsN.cls_vertN
#print axioms PtClsN.cls_dblN
#print axioms PtClsN.cls_chordN
