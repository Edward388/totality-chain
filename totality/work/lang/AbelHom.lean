/-
  lang/AbelHom — LGL Shimura step, piece E5 (curve case: the sum map is a group homomorphism on divisors). For
  divisors of points on the curve:
      Σ (D + E) = Σ D + Σ E                       (sum_app: concatenation, by associativity assoc_full)
      Σ (−D) = −Σ D                               (sum_neg: negD flips every sign; lang/ChordGroupNeg.pneg_add)
      Σ (D − D) = O                               (sum_sub_self)
  so with lang/AbelWell the classes of degree-0 divisors form a group isomorphic to E(k) through Σ.
    flipT, negD, tv_flip, on_negD, sum_app, sum_neg, sum_sub_self
  Lean 4 core plus lang/AbelWell, lang/ChordGroupNeg; proofs by hand, no axioms.
-/
import lang.AbelWell
import lang.ChordGroupNeg

namespace AbelHom

open DetChain LibRing ChordThird TangentThird ChordGroup AbelSum AbelWell

/-- flip the sign of a term. -/
def flipT {R : Type} : Bool × Pt R → Bool × Pt R
  | (true, P) => (false, P)
  | (false, P) => (true, P)

/-- −D. -/
def negD {R : Type} : List (Bool × Pt R) → List (Bool × Pt R)
  | [] => []
  | x :: d => flipT x :: negD d

section
variable {R : Type} (K : CRing R)

theorem tv_flip (x : Bool × Pt R) : tv K (flipT x) = pneg K (tv K x) := by
  obtain ⟨b, P⟩ := x
  cases b with
  | true => rfl
  | false => exact (neg_neg K P).symm

theorem on_negD (a2 a4 a6 : R) : ∀ d : List (Bool × Pt R), allOn K a2 a4 a6 d → allOn K a2 a4 a6 (negD d)
  | [], _ => trivial
  | (b, P) :: d, h => by
    cases b with
    | true => exact ⟨h.1, on_negD a2 a4 a6 d h.2⟩
    | false => exact ⟨h.1, on_negD a2 a4 a6 d h.2⟩

/-- **Σ (D + E) = Σ D + Σ E.** -/
theorem sum_app (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (e : List (Bool × Pt R)) (he : allOn K a2 a4 a6 e) :
    ∀ d : List (Bool × Pt R), allOn K a2 a4 a6 d →
      sumD K F a2 a4 (d ++ e) = padd K F a2 a4 (sumD K F a2 a4 d) (sumD K F a2 a4 e)
  | [], _ => rfl
  | x :: d, h => by
    show sumD K F a2 a4 (x :: (d ++ e)) = padd K F a2 a4 (sumD K F a2 a4 (x :: d)) (sumD K F a2 a4 e)
    rw [sum_cons K F a2 a4 x (d ++ e), sum_app F a2 a4 a6 hns e he d h.2, sum_cons K F a2 a4 x d]
    exact (ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns _ _ _ (tv_on K a2 a4 a6 x h.1)
      (on_sum K F a2 a4 a6 d h.2) (on_sum K F a2 a4 a6 e he)).symm

/-- **Σ (−D) = −Σ D.** -/
theorem sum_neg (F : FD K) (a2 a4 : R) : ∀ d : List (Bool × Pt R),
    sumD K F a2 a4 (negD d) = pneg K (sumD K F a2 a4 d)
  | [] => rfl
  | x :: d => by
    show sumD K F a2 a4 (flipT x :: negD d) = pneg K (sumD K F a2 a4 (x :: d))
    rw [sum_cons K F a2 a4 (flipT x) (negD d), sum_neg F a2 a4 d, sum_cons K F a2 a4 x d, tv_flip K x,
      ChordGroupNeg.pneg_add K F a2 a4]

/-- **Σ (D − D) = O.** -/
theorem sum_sub_self (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (d : List (Bool × Pt R)) (h : allOn K a2 a4 a6 d) :
    sumD K F a2 a4 (d ++ negD d) = Pt.O := by
  rw [sum_app K F a2 a4 a6 hns (negD d) (on_negD K a2 a4 a6 d h) d h, sum_neg K F a2 a4 d]
  exact add_neg K F a2 a4 (sumD K F a2 a4 d)

end

end AbelHom

#print axioms AbelHom.flipT
#print axioms AbelHom.negD
#print axioms AbelHom.tv_flip
#print axioms AbelHom.on_negD
#print axioms AbelHom.sum_app
#print axioms AbelHom.sum_neg
#print axioms AbelHom.sum_sub_self
