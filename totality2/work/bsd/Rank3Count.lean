/-
  bsd/Rank3Count.lean — T39 (goal G289h): the 32 points S + T (S a subset sum of P₁, P₂, P₃ of bsd/Rank3Lower,
  T ∈ E[2] ∪ {O}) have 32 pairwise different descent classes.  With Rank3Final.rank_le3 every class of a point lies
  in this set modulo the classes of doubles, so E_42486(ℚ)/2E_42486(ℚ) has exactly 32 = 2^(3+2) elements.
    clsA, clsB          the two class components of S + T (Rank3Lower.clsR)
    fld5_self           the field-wise Boolean equality is reflexive
    distChk             all 2¹² pairs of indices checked (rfl)
    classes_distinct    equal classes ⇒ equal subset and equal T
  Lean 4 core plus bsd/Rank3Lower.
-/
import bsd.Rank3Lower

namespace Rank3Count
open DblCls Rank3Lower

def clsA (c : Dep4.E4) (s t : Bool) : B5S.B5 := (Dep4.sum4 c B1 B2 B3 z5).xor ⟨s, t, t, t, t⟩
def clsB (c : Dep4.E4) (s t : Bool) : B5S.B5 := (Dep4.sum4 c B1' B2' B3' z5).xor ⟨s, Bool.xor s t, s, s, s⟩

theorem fld5_self : ∀ β : B5S.B5, VLin.fld5 β β = true
  | ⟨s, a, b, c, d⟩ => by cases s <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

def sameIdx (c : Dep4.E4) (s t : Bool) (c' : Dep4.E4) (s' t' : Bool) : Bool :=
  VSet.beqB c.e1 c'.e1 && VSet.beqB c.e2 c'.e2 && VSet.beqB c.e3 c'.e3 && VSet.beqB s s' && VSet.beqB t t'

def prem (c : Dep4.E4) (s t : Bool) (c' : Dep4.E4) (s' t' : Bool) : Bool :=
  !c.e4 && !c'.e4 && VLin.fld5 (clsA c s t) (clsA c' s' t') && VLin.fld5 (clsB c s t) (clsB c' s' t')

def distChk : Bool :=
  VSet.all2 fun e1 => VSet.all2 fun e2 => VSet.all2 fun e3 => VSet.all2 fun e4 =>
  VSet.all2 fun s => VSet.all2 fun t =>
  VSet.all2 fun f1 => VSet.all2 fun f2 => VSet.all2 fun f3 => VSet.all2 fun f4 =>
  VSet.all2 fun s' => VSet.all2 fun t' =>
    !prem ⟨e1, e2, e3, e4⟩ s t ⟨f1, f2, f3, f4⟩ s' t' || sameIdx ⟨e1, e2, e3, e4⟩ s t ⟨f1, f2, f3, f4⟩ s' t'

theorem distChk_true : distChk = true := rfl

theorem imp_of : ∀ (p q : Bool), (!p || q) = true → p = true → q = true
  | true, true, _, _ => rfl
  | true, false, h, _ => h
  | false, _, _, hp => Bool.noConfusion hp

theorem and4 (a b c d : Bool) (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true) :
    (a && b && c && d) = true := by
  subst ha; subst hb; subst hc; subst hd; rfl

theorem dist_app : ∀ (c : Dep4.E4) (s t : Bool) (c' : Dep4.E4) (s' t' : Bool),
    (!prem c s t c' s' t' || sameIdx c s t c' s' t') = true
  | ⟨e1, e2, e3, e4⟩, s, t, ⟨f1, f2, f3, f4⟩, s', t' =>
    Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _
      (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _ (Dep4.all2_app _
        distChk_true e1) e2) e3) e4) s) t) f1) f2) f3) f4) s') t'

/-- **Different (S, T) have different classes.** -/
theorem classes_distinct (c c' : Dep4.E4) (s t s' t' : Bool) (h4 : c.e4 = false) (h4' : c'.e4 = false)
    (ea : clsA c s t = clsA c' s' t') (eb : clsB c s t = clsB c' s' t') :
    c.e1 = c'.e1 ∧ c.e2 = c'.e2 ∧ c.e3 = c'.e3 ∧ s = s' ∧ t = t' := by
  have hp : prem c s t c' s' t' = true := by
    unfold prem
    rw [h4, h4', ea, eb]
    exact and4 _ _ _ _ rfl rfl (fld5_self _) (fld5_self _)
  have q := imp_of _ _ (dist_app c s t c' s' t') hp
  unfold sameIdx at q
  have q4 := Dep4.and_left q
  have q3 := Dep4.and_left q4
  have q2 := Dep4.and_left q3
  exact ⟨Dep4.beqB_eq (Dep4.and_left q2), Dep4.beqB_eq (Dep4.and_right q2), Dep4.beqB_eq (Dep4.and_right q3),
    Dep4.beqB_eq (Dep4.and_right q4), Dep4.beqB_eq (Dep4.and_right q)⟩

end Rank3Count

#print axioms Rank3Count.fld5_self
#print axioms Rank3Count.distChk_true
#print axioms Rank3Count.imp_of
#print axioms Rank3Count.and4
#print axioms Rank3Count.dist_app
#print axioms Rank3Count.classes_distinct
