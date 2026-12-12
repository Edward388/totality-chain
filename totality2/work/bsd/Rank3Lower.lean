/-
  bsd/Rank3Lower.lean — T39 (goal G289e-8): rank E_42486(ℚ) = 3 in point form.
  The three integral points of bsd/Rank3Cert12 (n = 42486)
      P₁ = (46818, 4255848),  P₂ = (63948, 12086172),  P₃ = (−5475, 3117465)
  lie on y² = x(x − n)(x + n), have descent classes
      P₁ : (2, 3),   P₂ : (3, 2·3·73),   P₃ : (−3·73, −1)        (x = β·s², x − n = β′·r²)
  and for every nonempty subset sum S of them and every T ∈ E[2] ∪ {O}, S + T is neither O nor a point with the
  abscissa of a double 2Q (its class is never (1, 1); a 2Q-abscissa has class (1, 1), bsd/DblCls).
  With Rank3Final.rank_le3 (any four points are dependent in that sense) the rank is exactly 3.
    pt_int                 an integral point with its class from integer identities (generic in the integers)
    o1 … c3                the three points
    no_bad                 the finite check over all subsets and all T (rfl)
    not_O, not_dbl         the lower bound
    rank_eq3               lower bound for P₁, P₂, P₃ together with rank_le3
  Lean 4 core plus bsd/Rank3Final, bsd/TransPts.
-/
import bsd.Rank3Final
import bsd.TransPts

namespace Rank3Lower
open DetChain LibRing LibRat QModel QCls B5S TransStep TransStep2 StepFull PtAdd QDec DblCls PtCls PtCls2 Rank3Final

/-- an integral point (X, Y) with x − n = A, x + n = B, x = β·S², x − n = β′·R² -/
theorem pt_int (X Y A B S R0 : Int) (β β' : B5)
    (hA : (X * Int.ofNat 1 + -42486 * Int.ofNat 1) * Int.ofNat 1 = A * Int.ofNat (1 * 1))
    (hB : (X * Int.ofNat 1 + - -42486 * Int.ofNat 1) * Int.ofNat 1 = B * Int.ofNat (1 * 1))
    (hY : Y * Y = X * A * B) (hX0 : TransPts.isZ X = false) (hA0 : TransPts.isZ A = false)
    (hB0 : TransPts.isZ B = false) (hS : TransPts.isZ S = false) (hR : TransPts.isZ R0 = false)
    (hx : X = β.cls * (S * S)) (hn : A = β'.cls * (R0 * R0)) :
    OnPt (Pt.A (castQ X) (castQ Y)) ∧ ClsPt (Pt.A (castQ X) (castQ Y)) β β' := by
  have eA : sub ratR (castQ X) nQ = castQ A := (const_sub X 42486).trans ((normQ_eq_iff _ _ _ _ _ _).2 hA)
  have eB : sub ratR (castQ X) (negQ nQ) = castQ B :=
    (congrArg (sub ratR (castQ X)) negQ_nQ).trans ((const_sub X (-42486)).trans ((normQ_eq_iff _ _ _ _ _ _).2 hB))
  refine ⟨?_, Or.inl ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · show OnE (castQ X) (castQ Y)
    unfold OnE DescentHomFull.f
    rw [sub0, eA, eB, ← castQ_mul, ← castQ_mul, ← castQ_mul, hY]
  · exact normQ_ne_zero (Nat.succ_pos 0) (TransPts.nz _ hX0)
  · exact fun h => normQ_ne_zero (Nat.succ_pos 0) (TransPts.nz _ hA0) (eA.symm.trans h)
  · exact fun h => normQ_ne_zero (Nat.succ_pos 0) (TransPts.nz _ hB0) (eB.symm.trans h)
  · unfold HC HasCls
    refine ⟨castQ S, castQ R0, normQ_ne_zero (Nat.succ_pos 0) (TransPts.nz _ hS),
      normQ_ne_zero (Nat.succ_pos 0) (TransPts.nz _ hR), ?_, ?_⟩
    · rw [hx, castQ_mul, castQ_mul]
      all_goals rfl
    · rw [eA, hn, castQ_mul, castQ_mul]
      all_goals rfl

def B1 : B5 := ⟨false, true, false, false, false⟩
def B1' : B5 := ⟨false, false, true, false, false⟩
def B2 : B5 := ⟨false, false, true, false, false⟩
def B2' : B5 := ⟨false, true, true, true, false⟩
def B3 : B5 := ⟨true, false, true, true, false⟩
def B3' : B5 := ⟨true, false, false, false, false⟩

def P1 : Pt := Pt.A (castQ 46818) (castQ 4255848)
def P2 : Pt := Pt.A (castQ 63948) (castQ 12086172)
def P3 : Pt := Pt.A (castQ (-5475)) (castQ 3117465)

theorem pc1 : OnPt P1 ∧ ClsPt P1 B1 B1' :=
  pt_int 46818 4255848 4332 89304 153 38 B1 B1' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem pc2 : OnPt P2 ∧ ClsPt P2 B2 B2' :=
  pt_int 63948 12086172 21462 106434 146 7 B2 B2' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem pc3 : OnPt P3 ∧ ClsPt P3 B3 B3' :=
  pt_int (-5475) 3117465 (-47961) 37011 5 219 B3 B3' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- the class is zero -/
def isz (β : B5) : Bool := !(β.s || β.a || β.b || β.c || β.d)

def bad (c : Dep4.E4) (s t : Bool) : Bool :=
  !c.e4 && Dep4.nz c && isz ((Dep4.sum4 c B1 B2 B3 z5).xor ⟨s, t, t, t, t⟩)
    && isz ((Dep4.sum4 c B1' B2' B3' z5).xor ⟨s, Bool.xor s t, s, s, s⟩)

def chk : Bool :=
  VSet.all2 fun e1 => VSet.all2 fun e2 => VSet.all2 fun e3 => VSet.all2 fun e4 =>
  VSet.all2 fun s => VSet.all2 fun t => !bad ⟨e1, e2, e3, e4⟩ s t

theorem chk_true : chk = true := rfl

/-- **No nonempty subset sum of P₁, P₂, P₃ plus a point of E[2] ∪ {O} has class (1, 1).** -/
theorem no_bad : ∀ (c : Dep4.E4) (s t : Bool), bad c s t = false
  | ⟨e1, e2, e3, e4⟩, s, t =>
    Dep4.not_true (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _
      (Dep4.all2_app _ (Dep4.all2_app _ chk_true e1) e2) e3) e4) s) t)

theorem bad_of (c : Dep4.E4) (s t : Bool) (hc4 : c.e4 = false) (hnz : Dep4.nz c = true)
    (e1 : (Dep4.sum4 c B1 B2 B3 z5).xor ⟨s, t, t, t, t⟩ = z5)
    (e2 : (Dep4.sum4 c B1' B2' B3' z5).xor ⟨s, Bool.xor s t, s, s, s⟩ = z5) : bad c s t = true := by
  unfold bad
  rw [hc4, hnz, e1, e2]
  all_goals rfl

theorem clsR (c : Dep4.E4) (s t : Bool) :
    ClsPt (add (sumP c P1 P2 P3 Pt.O) (torP s t))
      ((Dep4.sum4 c B1 B2 B3 z5).xor ⟨s, t, t, t, t⟩)
      ((Dep4.sum4 c B1' B2' B3' z5).xor ⟨s, Bool.xor s t, s, s, s⟩) :=
  cls_add _ _ _ _ _ _ (on_sumP c P1 P2 P3 Pt.O pc1.1 pc2.1 pc3.1 trivial) (on_torP s t)
    (cls_sumP c P1 P2 P3 Pt.O pc1.1 pc2.1 pc3.1 trivial B1 B2 B3 z5 B1' B2' B3' z5 pc1.2 pc2.2 pc3.2 ⟨rfl, rfl⟩)
    (cls_torP s t)

/-- **A nonempty subset sum plus T is not O.** -/
theorem not_O (c : Dep4.E4) (hc4 : c.e4 = false) (hnz : Dep4.nz c = true) (s t : Bool) :
    add (sumP c P1 P2 P3 Pt.O) (torP s t) ≠ Pt.O := by
  intro h
  have cR := clsR c s t
  rw [h] at cR
  obtain ⟨e1, e2⟩ := cR
  exact Bool.noConfusion ((no_bad c s t).symm.trans (bad_of c s t hc4 hnz e1 e2))

/-- **A nonempty subset sum plus T does not have the abscissa of a double.** -/
theorem not_dbl (c : Dep4.E4) (hc4 : c.e4 = false) (hnz : Dep4.nz c = true) (s t : Bool) (x y : Q)
    (h : add (sumP c P1 P2 P3 Pt.O) (torP s t) = Pt.A x y) (xq yq w : Q) (o : OnE xq yq)
    (hw : ratR.mul (TrianglePoint.two ratR yq) w = ratR.one) :
    DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w ≠ x := by
  intro hx
  have cR := clsR c s t
  rw [h] at cR
  have d := dbl_nd_cls xq yq w o hw
  rw [hx] at d
  obtain ⟨e1, e2⟩ := same_x x _ _ z5 z5 cR (Or.inl d)
  exact Bool.noConfusion ((no_bad c s t).symm.trans (bad_of c s t hc4 hnz e1 e2))

/-- **rank E_42486(ℚ) = 3, point form.** P₁, P₂, P₃ are independent modulo 2E(ℚ) + E[2], and any four points
    are dependent in the same sense. -/
theorem rank_eq3 :
    (∀ c : Dep4.E4, c.e4 = false → Dep4.nz c = true → ∀ s t : Bool,
      add (sumP c P1 P2 P3 Pt.O) (torP s t) ≠ Pt.O ∧
      ∀ x y : Q, add (sumP c P1 P2 P3 Pt.O) (torP s t) = Pt.A x y → ∀ xq yq w : Q, OnE xq yq →
        ratR.mul (TrianglePoint.two ratR yq) w = ratR.one → DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w ≠ x) ∧
    (∀ Q1 Q2 Q3 Q4 : Pt, OnPt Q1 → OnPt Q2 → OnPt Q3 → OnPt Q4 →
      ∃ c : Dep4.E4, Dep4.nz c = true ∧ ∃ s t : Bool,
        add (sumP c Q1 Q2 Q3 Q4) (torP s t) = Pt.O ∨
        ∃ x y : Q, add (sumP c Q1 Q2 Q3 Q4) (torP s t) = Pt.A x y ∧ ∃ xq yq w : Q, OnE xq yq ∧
          ratR.mul (TrianglePoint.two ratR yq) w = ratR.one ∧ DoublingGen.x2 ratR zeroQ nQ (negQ nQ) xq w = x) :=
  ⟨fun c hc4 hnz s t => ⟨not_O c hc4 hnz s t, fun x y h xq yq w o hw => not_dbl c hc4 hnz s t x y h xq yq w o hw⟩,
   fun Q1 Q2 Q3 Q4 o1 o2 o3 o4 => rank_le3 Q1 Q2 Q3 Q4 o1 o2 o3 o4⟩

end Rank3Lower

#print axioms Rank3Lower.pt_int
#print axioms Rank3Lower.pc1
#print axioms Rank3Lower.pc2
#print axioms Rank3Lower.pc3
#print axioms Rank3Lower.chk_true
#print axioms Rank3Lower.no_bad
#print axioms Rank3Lower.bad_of
#print axioms Rank3Lower.clsR
#print axioms Rank3Lower.not_O
#print axioms Rank3Lower.not_dbl
#print axioms Rank3Lower.rank_eq3
