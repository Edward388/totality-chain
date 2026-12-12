/-
  bsd/AssembleN.lean — T39 (goal G289f-4h-5d): clearing the first coordinate of a descent class by translation points,
  for a rational parameter n and classes over a prime list (bsd/Assemble2 is the case n = 42486).
    St               (x, y) ∈ E_n(Q) away from E[2], class (β, β′), (β, β′) ∉ V
    tor_inV          the classes of E[2] lie in V (from vtor)
    TP, TPok         a translation point: a rational point away from E[2] with class (c, c′), and V-membership
                     unchanged by adding (c, c′) (checked on all classes at each instance)
    trans_byN        St for (β, β′)  ⇒  St for (β ⊕ c, β′ ⊕ c′)       (class additivity, PtClsN2.cls_addN)
    applyL, trans_list   the same along a list of translation points
    allCL_app        a Boolean check over all well-formed classes (allBits)
    img_of_clear     if every class has a list of translation points clearing its first coordinate, and no St has
                     first coordinate 1, then every point away from E[2] has its class in V (the input img of
                     Rank3FinalN.rank_le3N)
  Lean 4 core plus bsd/Rank3FinalN.
-/
import bsd.Rank3FinalN

namespace AssembleN
open DetChain LibRing LibRat QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtAdd PtAddN DblClsN
  PtClsN PtClsN2 TorClsN0 Dep4 Rank3FinalN

def St (n : Q) (ps : List Nat) (inV : CL → CL → Bool) (x y : Q) (β β' : CL) : Prop :=
  OnEn n x y ∧ NDn n x ∧ HCc n ps x β β' ∧ WF ps β ∧ WF ps β' ∧ inV β β' = false

theorem tor_inV (n : Q) (ps : List Nat) (D : TorData n ps) (inV : CL → CL → Bool)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true) (x : Q) (β β' : CL)
    (h : TorClsN n ps D x β β') : inV β β' = true := by
  cases h with
  | inl h => obtain ⟨_, e1, e2⟩ := h; rw [e1, e2]; exact vtor true false
  | inr h =>
    cases h with
    | inl h => obtain ⟨_, e1, e2⟩ := h; rw [e1, e2]; exact vtor false true
    | inr h => obtain ⟨_, e1, e2⟩ := h; rw [e1, e2]; exact vtor true true

/-- **One translation step.** -/
theorem trans_byN (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (inV : CL → CL → Bool)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true) (x y : Q) (β β' : CL)
    (hs : St n ps inV x y β β') (qx qy : Q) (q q' : CL) (qon : OnEn n qx qy) (qnd : NDn n qx)
    (qhc : HCc n ps qx q q') (qw : WF ps q) (qw' : WF ps q')
    (qinv : inV (cxor β q) (cxor β' q') = inV β β') :
    ∃ x' y' : Q, St n ps inV x' y' (cxor β q) (cxor β' q') := by
  obtain ⟨o, nd, hc, w, w', hV⟩ := hs
  have c1 : ClsPtN n ps D (Pt.A x y) β β' := ⟨w, w', Or.inl ⟨nd, hc⟩⟩
  have c2 : ClsPtN n ps D (Pt.A qx qy) q q' := ⟨qw, qw', Or.inl ⟨qnd, qhc⟩⟩
  have c3 := cls_addN n ps H.hc H.hp D H.R H.hn H.h0n H.hn0 H.hm0 (Pt.A x y) (Pt.A qx qy) β β' q q' o qon c1 c2
  have oS : OnPtN n (addN n (Pt.A x y) (Pt.A qx qy)) := on_addN n _ _ o qon
  have hf : inV (cxor β q) (cxor β' q') = false := qinv.trans hV
  generalize addN n (Pt.A x y) (Pt.A qx qy) = S at c3 oS
  cases S with
  | O =>
    obtain ⟨e1, e2⟩ := c3
    rw [e1, e2] at hf
    exact Bool.noConfusion (hf.symm.trans (vtor false false))
  | A x' y' =>
    obtain ⟨_, _, hcase⟩ := c3
    cases hcase with
    | inl h => exact ⟨x', y', oS, h.1, h.2, wf_cxor ps β q w qw, wf_cxor ps β' q' w' qw', hf⟩
    | inr h => exact Bool.noConfusion (hf.symm.trans (tor_inV n ps D inV vtor x' _ _ h))

/-- a translation point -/
structure TP where
  x : Q
  y : Q
  c : CL
  c' : CL

def TPok (n : Q) (ps : List Nat) (inV : CL → CL → Bool) (t : TP) : Prop :=
  OnEn n t.x t.y ∧ NDn n t.x ∧ HCc n ps t.x t.c t.c' ∧ WF ps t.c ∧ WF ps t.c' ∧
    ∀ β β' : CL, WF ps β → WF ps β' → inV (cxor β t.c) (cxor β' t.c') = inV β β'

def applyL : List TP → CL → CL → CL × CL
  | [], β, β' => (β, β')
  | t :: ts, β, β' => applyL ts (cxor β t.c) (cxor β' t.c')

/-- **Translation along a list.** -/
theorem trans_list (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (inV : CL → CL → Bool)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true) :
    ∀ (ts : List TP), (∀ t, t ∈ ts → TPok n ps inV t) → ∀ (x y : Q) (β β' : CL), St n ps inV x y β β' →
      ∃ x' y' : Q, St n ps inV x' y' (applyL ts β β').1 (applyL ts β β').2
  | [], _, x, y, β, β', hs => ⟨x, y, hs⟩
  | t :: ts, hok, x, y, β, β', hs => by
    obtain ⟨to, tnd, thc, tw, tw', tinv⟩ := hok t (List.Mem.head ts)
    have hs' := hs
    obtain ⟨_, _, _, w, w', _⟩ := hs'
    obtain ⟨x1, y1, h1⟩ := trans_byN n ps D H inV vtor x y β β' hs t.x t.y t.c t.c' to tnd thc tw tw'
      (tinv β β' w w')
    exact trans_list n ps D H inV vtor ts (fun s hs => hok s (List.Mem.tail t hs)) x1 y1 _ _ h1

/-- a Boolean check over all well-formed classes -/
def allCL (k : Nat) (f : CL → Bool) : Bool := allBits k (fun b => f ⟨true, b⟩ && f ⟨false, b⟩)

theorem allCL_app (ps : List Nat) (f : CL → Bool) (h : allCL ps.length f = true) (β : CL) (w : WF ps β) :
    f β = true := by
  have h1 := allBits_app ps.length (fun b => f ⟨true, b⟩ && f ⟨false, b⟩) h β.b w
  cases β with
  | mk s b =>
    cases s with
    | true => exact and_l h1
    | false => exact and_r h1

/-- **The Selmer bound from a clearing certificate.**  comb β lists translation points whose classes clear the first
    coordinate β; hfin: no point has a class (1, β′) outside V. -/
theorem img_of_clear (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (inV : CL → CL → Bool)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true)
    (hex : ∀ x y : Q, OnEn n x y → NDn n x → ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β')
    (comb : CL → List TP) (hok : ∀ β : CL, ∀ t, t ∈ comb β → TPok n ps inV t)
    (hclr : ∀ β β' : CL, WF ps β → WF ps β' → (applyL (comb β) β β').1 = zc ps)
    (hfin : ∀ x y : Q, ∀ β' : CL, St n ps inV x y (zc ps) β' → False) :
    ∀ x y : Q, OnEn n x y → NDn n x → ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β' ∧ inV β β' = true := by
  intro x y o nd
  obtain ⟨β, β', w, w', hc⟩ := hex x y o nd
  cases hv : inV β β' with
  | true => exact ⟨β, β', w, w', hc, hv⟩
  | false =>
    have hs : St n ps inV x y β β' := ⟨o, nd, hc, w, w', hv⟩
    obtain ⟨x1, y1, h1⟩ := trans_list n ps D H inV vtor (comb β) (hok β) x y β β' hs
    rw [hclr β β' w w'] at h1
    exact (hfin x1 y1 _ h1).elim

end AssembleN

#print axioms AssembleN.tor_inV
#print axioms AssembleN.trans_byN
#print axioms AssembleN.trans_list
#print axioms AssembleN.allCL_app
#print axioms AssembleN.img_of_clear
