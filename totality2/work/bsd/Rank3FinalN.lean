/-
  bsd/Rank3FinalN.lean — T39 (goal G289f-4h, assembly): rank E_n(ℚ) ≤ 3 in finite form for a rational parameter n,
  from two curve-specific inputs (bsd/Rank3Final is the case n = 42486):
    img   every point away from E[2] has a class (β₁, β₂) with inV β₁ β₂ = true      (the 2-Selmer bound)
    dep   any four classes in V are dependent modulo the classes of E[2]              (finite linear algebra)
  For any four rational points P₁, …, P₄ there are a nonempty S ⊆ {1, 2, 3, 4} and T ∈ E[2] ∪ {O} with
      Σ_{i∈S} Pᵢ + T = O   or   x(Σ_{i∈S} Pᵢ + T) = x(2Q) for a rational point Q.
    Hyp                        chkL, posL, TorRel, n ≠ 0, ±n not squares
    selPN, sumPN, selC, sum4C  subset sums of points and of classes
    torPN, tcA, tcB            the points of E[2] ∪ {O} and their classes
    cls_sumPN, cls_torPN, cls_existsN, kernel_ptN, rank_le3N
  Lean 4 core plus bsd/PtClsN2, bsd/Rank3Final.
-/
import bsd.PtClsN2
import bsd.Rank3Final

namespace Rank3FinalN
open DetChain LibRing LibRat QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtAdd PtAddN DblClsN
  PtClsN PtClsN2 TorClsN0 Dep4

structure Hyp (n : Q) (ps : List Nat) (D : TorData n ps) : Prop where
  hc : chkL ps = true
  hp : posL ps = true
  R : TorRel n ps D
  hn : n ≠ zeroQ
  h0n : ∀ T : Q, sub ratR zeroQ n ≠ ratR.mul T T
  hn0 : ∀ T : Q, sub ratR n zeroQ ≠ ratR.mul T T
  hm0 : ∀ T : Q, sub ratR (negQ n) zeroQ ≠ ratR.mul T T

def selPN (e : Bool) (P : Pt) : Pt :=
  match e with
  | true => P
  | false => Pt.O

def selC (ps : List Nat) (e : Bool) (β : CL) : CL :=
  match e with
  | true => β
  | false => zc ps

def sumPN (n : Q) (c : E4) (P1 P2 P3 P4 : Pt) : Pt :=
  addN n (addN n (selPN c.e1 P1) (selPN c.e2 P2)) (addN n (selPN c.e3 P3) (selPN c.e4 P4))

def sum4C (ps : List Nat) (c : E4) (β1 β2 β3 β4 : CL) : CL :=
  cxor (cxor (selC ps c.e1 β1) (selC ps c.e2 β2)) (cxor (selC ps c.e3 β3) (selC ps c.e4 β4))

theorem on_selPN (n : Q) (e : Bool) (P : Pt) (o : OnPtN n P) : OnPtN n (selPN e P) := by
  cases e with
  | true => exact o
  | false => exact trivial

theorem cls_selC (n : Q) (ps : List Nat) (D : TorData n ps) (e : Bool) (P : Pt) (β β' : CL)
    (c : ClsPtN n ps D P β β') : ClsPtN n ps D (selPN e P) (selC ps e β) (selC ps e β') := by
  cases e with
  | true => exact c
  | false => exact ⟨rfl, rfl⟩

theorem on_sumPN (n : Q) (c : E4) (P1 P2 P3 P4 : Pt) (o1 : OnPtN n P1) (o2 : OnPtN n P2) (o3 : OnPtN n P3)
    (o4 : OnPtN n P4) : OnPtN n (sumPN n c P1 P2 P3 P4) :=
  on_addN n _ _ (on_addN n _ _ (on_selPN n _ _ o1) (on_selPN n _ _ o2))
    (on_addN n _ _ (on_selPN n _ _ o3) (on_selPN n _ _ o4))

theorem cls_sumPN (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (c : E4) (P1 P2 P3 P4 : Pt)
    (o1 : OnPtN n P1) (o2 : OnPtN n P2) (o3 : OnPtN n P3) (o4 : OnPtN n P4)
    (β1 β2 β3 β4 β1' β2' β3' β4' : CL) (c1 : ClsPtN n ps D P1 β1 β1') (c2 : ClsPtN n ps D P2 β2 β2')
    (c3 : ClsPtN n ps D P3 β3 β3') (c4 : ClsPtN n ps D P4 β4 β4') :
    ClsPtN n ps D (sumPN n c P1 P2 P3 P4) (sum4C ps c β1 β2 β3 β4) (sum4C ps c β1' β2' β3' β4') :=
  cls_addN n ps H.hc H.hp D H.R H.hn H.h0n H.hn0 H.hm0 _ _ _ _ _ _
    (on_addN n _ _ (on_selPN n _ _ o1) (on_selPN n _ _ o2)) (on_addN n _ _ (on_selPN n _ _ o3) (on_selPN n _ _ o4))
    (cls_addN n ps H.hc H.hp D H.R H.hn H.h0n H.hn0 H.hm0 _ _ _ _ _ _ (on_selPN n _ _ o1) (on_selPN n _ _ o2)
      (cls_selC n ps D _ _ _ _ c1) (cls_selC n ps D _ _ _ _ c2))
    (cls_addN n ps H.hc H.hp D H.R H.hn H.h0n H.hn0 H.hm0 _ _ _ _ _ _ (on_selPN n _ _ o3) (on_selPN n _ _ o4)
      (cls_selC n ps D _ _ _ _ c3) (cls_selC n ps D _ _ _ _ c4))

/-- the points of E[2] ∪ {O}: T_{s,t} = s·T0 + t·T1 -/
def torPN (n : Q) (s t : Bool) : Pt :=
  match s, t with
  | false, false => Pt.O
  | true, false => Pt.A zeroQ ratR.zero
  | false, true => Pt.A n ratR.zero
  | true, true => Pt.A (negQ n) ratR.zero

def tcA (ps : List Nat) {n : Q} (D : TorData n ps) (s t : Bool) : CL :=
  match s, t with
  | false, false => zc ps
  | true, false => ⟨xor D.k0m D.k0n, xorL D.b0m D.b0n⟩
  | false, true => ⟨D.kn0, D.bn0⟩
  | true, true => ⟨D.km0, D.bm0⟩

def tcB (ps : List Nat) {n : Q} (D : TorData n ps) (s t : Bool) : CL :=
  match s, t with
  | false, false => zc ps
  | true, false => ⟨D.k0n, D.b0n⟩
  | false, true => ⟨xor D.knm D.kn0, xorL D.bnm D.bn0⟩
  | true, true => ⟨D.kmn, D.bmn⟩

theorem on_torPN (n : Q) : ∀ s t : Bool, OnPtN n (torPN n s t)
  | false, false => trivial
  | true, false => Rank3Final.root1 ratR zeroQ n (negQ n)
  | false, true => Rank3Final.root2 ratR zeroQ n (negQ n)
  | true, true => Rank3Final.root3 ratR zeroQ n (negQ n)

theorem wf_tcA (n : Q) (ps : List Nat) (D : TorData n ps) : ∀ s t : Bool, WF ps (tcA ps D s t)
  | false, false => wf_zc ps
  | true, false => xorL_lenL ps _ _ D.l0m D.l0n
  | false, true => D.ln0
  | true, true => D.lm0

theorem wf_tcB (n : Q) (ps : List Nat) (D : TorData n ps) : ∀ s t : Bool, WF ps (tcB ps D s t)
  | false, false => wf_zc ps
  | true, false => D.l0n
  | false, true => xorL_lenL ps _ _ D.lnm D.ln0
  | true, true => D.lmn

theorem cls_torPN (n : Q) (ps : List Nat) (D : TorData n ps) :
    ∀ s t : Bool, ClsPtN n ps D (torPN n s t) (tcA ps D s t) (tcB ps D s t)
  | false, false => ⟨rfl, rfl⟩
  | true, false => ⟨wf_tcA n ps D true false, wf_tcB n ps D true false, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  | false, true => ⟨wf_tcA n ps D false true, wf_tcB n ps D false true, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  | true, true => ⟨wf_tcA n ps D true true, wf_tcB n ps D true true, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

/-- **Every point has a class in V**, given the Selmer bound img and the classes of E[2] in V. -/
theorem cls_existsN (n : Q) (ps : List Nat) (D : TorData n ps) (inV : CL → CL → Bool)
    (img : ∀ x y : Q, OnEn n x y → NDn n x →
      ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β' ∧ inV β β' = true)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true) :
    ∀ P : Pt, OnPtN n P → ∃ β β' : CL, ClsPtN n ps D P β β' ∧ inV β β' = true
  | Pt.O, _ => ⟨zc ps, zc ps, ⟨rfl, rfl⟩, vtor false false⟩
  | Pt.A x y, o => by
    cases Int.decEq x.num 0 with
    | isTrue h0 =>
      have e : x = zeroQ := zero_eq _ h0
      subst e
      exact ⟨_, _, ⟨wf_tcA n ps D true false, wf_tcB n ps D true false,
        Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, vtor true false⟩
    | isFalse h0 =>
      cases Int.decEq (sub ratR x n).num 0 with
      | isTrue h1 =>
        have e : x = n := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h1)
        subst x
        exact ⟨_, _, ⟨wf_tcA n ps D false true, wf_tcB n ps D false true,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩, vtor false true⟩
      | isFalse h1 =>
        cases Int.decEq (sub ratR x (negQ n)).num 0 with
        | isTrue h2 =>
          have e : x = negQ n := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h2)
          subst x
          exact ⟨_, _, ⟨wf_tcA n ps D true true, wf_tcB n ps D true true,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩, vtor true true⟩
        | isFalse h2 =>
          have nd : NDn n x := ⟨ne_of_num' h0, ne_of_num' h1, ne_of_num' h2⟩
          obtain ⟨β, β', w, w', hc, hv⟩ := img x y o nd
          exact ⟨β, β', ⟨w, w', Or.inl ⟨nd, hc⟩⟩, hv⟩

/-- the trivial class times a square is a square -/
theorem triv_sq (ps : List Nat) (m : Int) :
    castQ (clsL false ps (zL ps) * (m * m)) = ratR.mul (castQ m) (castQ m) :=
  (castQ_sq _ _).trans (one_mulQ ps _)

theorem zc_inj (ps : List Nat) (k : Bool) (b : List Bool) (h : CL.mk k b = zc ps) : k = false ∧ b = zL ps :=
  ⟨congrArg CL.s h, congrArg CL.b h⟩

/-- **A point of class 0 is O or has the abscissa of a double.** -/
theorem kernel_ptN (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (P : Pt) (o : OnPtN n P)
    (c : ClsPtN n ps D P (zc ps) (zc ps)) :
    P = Pt.O ∨ ∃ x y : Q, P = Pt.A x y ∧ ∃ xq yq w : Q, OnEn n xq yq ∧
      ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ n (negQ n) xq w = x := by
  cases P with
  | O => exact Or.inl rfl
  | A x y =>
    right
    refine ⟨x, y, rfl, ?_⟩
    obtain ⟨_, _, c⟩ := c
    rcases c with ⟨nd, hc⟩ | t
    · obtain ⟨s, r, _, _, ex, exn⟩ := hc
      exact kernel_n n x y s r H.hn o (ex.trans (one_mulQ ps _)) (exn.trans (one_mulQ ps _)) nd.1 nd.2.1
    · rcases t with ⟨e, _, b2⟩ | ⟨e, b1, _⟩ | ⟨e, b1, _⟩
      · obtain ⟨k, b⟩ := zc_inj ps _ _ b2.symm
        have h := D.e0n
        rw [k, b, triv_sq] at h
        exact (H.h0n _ h).elim
      · obtain ⟨k, b⟩ := zc_inj ps _ _ b1.symm
        have h := D.en0
        rw [k, b, triv_sq] at h
        exact (H.hn0 _ h).elim
      · obtain ⟨k, b⟩ := zc_inj ps _ _ b1.symm
        have h := D.em0
        rw [k, b, triv_sq] at h
        exact (H.hm0 _ h).elim

/-- **rank E_n(ℚ) ≤ 3, finite form**, from the Selmer bound img and the dependency dep. -/
theorem rank_le3N (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (inV : CL → CL → Bool)
    (img : ∀ x y : Q, OnEn n x y → NDn n x →
      ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β' ∧ inV β β' = true)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true)
    (dep : ∀ β1 β2 β3 β4 β1' β2' β3' β4' : CL, inV β1 β1' = true → inV β2 β2' = true → inV β3 β3' = true →
      inV β4 β4' = true → ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
        sum4C ps c β1 β2 β3 β4 = tcA ps D s t ∧ sum4C ps c β1' β2' β3' β4' = tcB ps D s t)
    (P1 P2 P3 P4 : Pt) (o1 : OnPtN n P1) (o2 : OnPtN n P2) (o3 : OnPtN n P3) (o4 : OnPtN n P4) :
    ∃ c : E4, nz c = true ∧ ∃ s t : Bool,
      addN n (sumPN n c P1 P2 P3 P4) (torPN n s t) = Pt.O ∨
      ∃ x y : Q, addN n (sumPN n c P1 P2 P3 P4) (torPN n s t) = Pt.A x y ∧ ∃ xq yq w : Q, OnEn n xq yq ∧
        ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ n (negQ n) xq w = x := by
  obtain ⟨β1, β1', c1, v1⟩ := cls_existsN n ps D inV img vtor P1 o1
  obtain ⟨β2, β2', c2, v2⟩ := cls_existsN n ps D inV img vtor P2 o2
  obtain ⟨β3, β3', c3, v3⟩ := cls_existsN n ps D inV img vtor P3 o3
  obtain ⟨β4, β4', c4, v4⟩ := cls_existsN n ps D inV img vtor P4 o4
  obtain ⟨c, hn, s, t, e1, e2⟩ := dep β1 β2 β3 β4 β1' β2' β3' β4' v1 v2 v3 v4
  refine ⟨c, hn, s, t, ?_⟩
  have cS := cls_sumPN n ps D H c P1 P2 P3 P4 o1 o2 o3 o4 β1 β2 β3 β4 β1' β2' β3' β4' c1 c2 c3 c4
  rw [e1, e2] at cS
  have oS := on_sumPN n c P1 P2 P3 P4 o1 o2 o3 o4
  have cR := cls_addN n ps H.hc H.hp D H.R H.hn H.h0n H.hn0 H.hm0 _ _ _ _ _ _ oS (on_torPN n s t) cS
    (cls_torPN n ps D s t)
  rw [cxor_self ps _ (wf_tcA n ps D s t), cxor_self ps _ (wf_tcB n ps D s t)] at cR
  exact kernel_ptN n ps D H _ (on_addN n _ _ oS (on_torPN n s t)) cR

end Rank3FinalN

#print axioms Rank3FinalN.on_selPN
#print axioms Rank3FinalN.cls_selC
#print axioms Rank3FinalN.on_sumPN
#print axioms Rank3FinalN.cls_sumPN
#print axioms Rank3FinalN.on_torPN
#print axioms Rank3FinalN.wf_tcA
#print axioms Rank3FinalN.wf_tcB
#print axioms Rank3FinalN.cls_torPN
#print axioms Rank3FinalN.cls_existsN
#print axioms Rank3FinalN.triv_sq
#print axioms Rank3FinalN.zc_inj
#print axioms Rank3FinalN.kernel_ptN
#print axioms Rank3FinalN.rank_le3N
