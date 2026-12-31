/-
  lang/AbelWell — LGL Shimura step, piece E5 (curve case: the sum map is well defined on linear-equivalence
  classes). For divisors of points on the curve (allOn), every elementary move of lang/AbelSum keeps the
  group-law sum (mv_sum: chord by associativity lang/ChordGroupAssocAll.assoc_full, swap by associativity and
  commutativity, neg / zero / congruence directly), hence so does linear equivalence (lin_sum). With
  lang/AbelSum.reduce: if D ∼ (P) + Z with Z supported at O then P = Σ D (abel_point), i.e. the class of D
  determines the point, and D ↦ Σ D is the inverse of P ↦ (P) − (O) on these classes.
    tv, allOn, sum_cons, tv_on, on_sum, sum_allO, mv_sum, lin_sum, abel_point
  Lean 4 core plus lang/AbelSum, lang/ChordGroupAssocAll, lang/AssocNeg; proofs by hand, no axioms.
-/
import lang.AbelSum
import lang.ChordGroupAssocAll
import lang.AssocNeg

namespace AbelWell

open DetChain LibRing ChordThird TangentThird ChordGroup AbelSum

section
variable {R : Type} (K : CRing R)

/-- the point contributed by a signed term. -/
def tv : Bool × Pt R → Pt R
  | (true, P) => P
  | (false, P) => pneg K P

/-- all points of the divisor lie on the curve. -/
def allOn (a2 a4 a6 : R) : List (Bool × Pt R) → Prop
  | [] => True
  | (_, p) :: d => OnC K a2 a4 a6 p ∧ allOn a2 a4 a6 d

theorem sum_cons (F : FD K) (a2 a4 : R) (x : Bool × Pt R) (d : List (Bool × Pt R)) :
    sumD K F a2 a4 (x :: d) = padd K F a2 a4 (tv K x) (sumD K F a2 a4 d) := by
  obtain ⟨b, P⟩ := x
  cases b with
  | true => rfl
  | false => rfl

theorem tv_on (a2 a4 a6 : R) (x : Bool × Pt R) (h : OnC K a2 a4 a6 x.2) : OnC K a2 a4 a6 (tv K x) := by
  obtain ⟨b, P⟩ := x
  cases b with
  | true => exact h
  | false => exact AssocNeg.on_neg K a2 a4 a6 P h

theorem on_sum (F : FD K) (a2 a4 a6 : R) : ∀ d : List (Bool × Pt R), allOn K a2 a4 a6 d →
    OnC K a2 a4 a6 (sumD K F a2 a4 d)
  | [], _ => trivial
  | x :: d, h => by
    rw [sum_cons K F a2 a4 x d]
    exact on_add K F a2 a4 a6 _ _ (tv_on K a2 a4 a6 x h.1) (on_sum F a2 a4 a6 d h.2)

theorem sum_allO (F : FD K) (a2 a4 : R) : ∀ z : List (Bool × Pt R), allO z → sumD K F a2 a4 z = Pt.O
  | [], _ => rfl
  | (b, P) :: z, h => by
    have hP : P = Pt.O := h.1
    rw [sum_cons K F a2 a4 (b, P) z, sum_allO F a2 a4 z h.2, hP]
    cases b with
    | true => rfl
    | false => rfl

/-- **each move keeps the sum (and the points on the curve).** -/
theorem mv_sum (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) {d e : List (Bool × Pt R)}
    (m : Mv K F a2 a4 d e) : allOn K a2 a4 a6 d → sumD K F a2 a4 d = sumD K F a2 a4 e ∧ allOn K a2 a4 a6 e := by
  induction m with
  | chord P Q d =>
    intro h
    obtain ⟨hP, hQ, hd⟩ := h
    refine ⟨?_, ⟨on_add K F a2 a4 a6 P Q hP hQ, trivial, hd⟩⟩
    show padd K F a2 a4 P (padd K F a2 a4 Q (sumD K F a2 a4 d))
      = padd K F a2 a4 (padd K F a2 a4 P Q) (sumD K F a2 a4 d)
    exact (ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns P Q _ hP hQ (on_sum K F a2 a4 a6 d hd)).symm
  | neg P d =>
    intro h
    obtain ⟨hP, hd⟩ := h
    exact ⟨rfl, ⟨AssocNeg.on_neg K a2 a4 a6 P hP, trivial, trivial, hd⟩⟩
  | zero d =>
    intro h
    exact ⟨rfl, ⟨trivial, trivial, h⟩⟩
  | swap x y d =>
    intro h
    obtain ⟨hx, hy, hd⟩ := h
    refine ⟨?_, ⟨hy, hx, hd⟩⟩
    rw [sum_cons K F a2 a4 x (y :: d), sum_cons K F a2 a4 y d, sum_cons K F a2 a4 y (x :: d), sum_cons K F a2 a4 x d]
    have ox := tv_on K a2 a4 a6 x hx
    have oy := tv_on K a2 a4 a6 y hy
    have os := on_sum K F a2 a4 a6 d hd
    rw [← ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns _ _ _ ox oy os,
      add_comm K F a2 a4 a6 _ _ ox oy, ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns _ _ _ oy ox os]
  | cons x _ ih =>
    intro h
    obtain ⟨hx, hd⟩ := h
    obtain ⟨e1, he⟩ := ih hd
    refine ⟨?_, ⟨hx, he⟩⟩
    rw [sum_cons, sum_cons, e1]

/-- **linear equivalence keeps the sum.** -/
theorem lin_sum (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) {d e : List (Bool × Pt R)}
    (l : Lin K F a2 a4 d e) : allOn K a2 a4 a6 d → sumD K F a2 a4 d = sumD K F a2 a4 e := by
  induction l with
  | refl _ => intro _; rfl
  | step m _ ih =>
    intro h
    obtain ⟨e1, he⟩ := mv_sum K F a2 a4 a6 hns m h
    rw [e1]
    exact ih he

/-- **the class of D determines the point: D ∼ (P) + Z (Z at O) ⇒ P = Σ D.** -/
theorem abel_point (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (d z : List (Bool × Pt R)) (P : Pt R)
    (hd : allOn K a2 a4 a6 d) (hz : allO z) (l : Lin K F a2 a4 d ((true, P) :: z)) : P = sumD K F a2 a4 d := by
  have e := lin_sum K F a2 a4 a6 hns l hd
  rw [e]
  show P = padd K F a2 a4 P (sumD K F a2 a4 z)
  rw [sum_allO K F a2 a4 z hz, add_O_r]

end

end AbelWell

#print axioms AbelWell.tv
#print axioms AbelWell.allOn
#print axioms AbelWell.sum_cons
#print axioms AbelWell.tv_on
#print axioms AbelWell.on_sum
#print axioms AbelWell.sum_allO
#print axioms AbelWell.mv_sum
#print axioms AbelWell.lin_sum
#print axioms AbelWell.abel_point
