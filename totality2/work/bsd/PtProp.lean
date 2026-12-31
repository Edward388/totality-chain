/-
  bsd/PtProp.lean — BSD goal T39F-E1e-3l (a tool for AssocCov): a triple of K = Q[t]/(g) with a nonzero entry that is
  proportional to a point of E(K) is itself a point of E(K). The Weierstrass cubic eqE E is homogeneous of degree 3
  (homog_E), so evaluation at [l X : l Y : l Z] is l^3 times evaluation at [X : Y : Z] (bsd/HomScale.eval_scale;
  pt_of_scale); proportional triples differ by such a scalar (bsd/MapsIn1.scale_ex; pt_prop).
    homog_E      eqE E is homogeneous of degree 3
    len_E        its monomials have 3 exponents
    pt_of_scale  [l X : l Y : l Z] is a point when [X : Y : Z] is and some entry is nonzero
    pt_prop      a nonzero triple proportional to a point is a point
  Lean 4 core plus bsd/HomScale, bsd/MapsIn1, bsd/KEval. Proofs by hand.
-/
import bsd.HomScale
import bsd.MapsIn1
import bsd.KEval
import bsd.PtScale

namespace PtProp
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

/-- eqE E is homogeneous of degree 3. -/
theorem homog_E (E : WCurve) : Homog (eqE E) 3 := by
  intro m hm
  cases hm with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h =>
  cases h with
  | head => rfl
  | tail _ h => exact nomatch h

/-- The monomials of eqE E have 3 exponents. -/
theorem len_E {R : Type} (E : WCurve) (a b c : R) : ∀ m, m ∈ eqE E → m.2.length ≤ [a, b, c].length := by
  intro m hm
  cases hm with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h =>
  cases h with
  | head => exact Nat.le_refl 3
  | tail _ h => exact nomatch h

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

/-- **[l X : l Y : l Z] is a point of E(K)** when [X : Y : Z] is and some entry is nonzero. -/
theorem pt_of_scale (E : WCurve) (X Y Z l : Kt g) (hP : PtE g E [X.1, Y.1, Z.1])
    (hnz : NzK [(CRing.mul (kRing g n hg hg1) l X).1, (CRing.mul (kRing g n hg hg1) l Y).1, (CRing.mul (kRing g n hg hg1) l Z).1]) :
    PtE g E [(CRing.mul (kRing g n hg hg1) l X).1, (CRing.mul (kRing g n hg hg1) l Y).1, (CRing.mul (kRing g n hg hg1) l Z).1] := by
  have s := HomScale.eval_scale (kRing g n hg hg1) (kofIntK g n hg hg1) l 3 [X, Y, Z] (eqE E) (homog_E E) (len_E E X Y Z)
  have e := eval_val g n hg hg1 (eqE E) ([X, Y, Z].map (CRing.mul (kRing g n hg hg1) l))
  have e1 := eval_val g n hg hg1 (eqE E) [X, Y, Z]
  have hz : evalG (CRing.add (kRing g n hg hg1)) (CRing.mul (kRing g n hg hg1)) (CRing.zero (kRing g n hg hg1)) (CRing.one (kRing g n hg hg1)) (kofIntK g n hg hg1)
      (eqE E) [X, Y, Z] = CRing.zero (kRing g n hg hg1) := Subtype.ext (e1.trans (hP.2 (eqE E) (List.Mem.head _)))
  rw [hz] at s
  have z : CRing.mul (kRing g n hg hg1) (powG (CRing.mul (kRing g n hg hg1)) (CRing.one (kRing g n hg hg1)) l 3) (CRing.zero (kRing g n hg hg1)) = CRing.zero (kRing g n hg hg1) := by
    generalize powG (CRing.mul (kRing g n hg hg1)) (CRing.one (kRing g n hg hg1)) l 3 = T
    lib_ring
  rw [z] at s
  refine ⟨⟨rfl, ?_, hnz⟩, ?_⟩
  · intro a ha
    cases ha with
    | head => exact (CRing.mul (kRing g n hg hg1) l X).2
    | tail _ ha =>
      cases ha with
      | head => exact (CRing.mul (kRing g n hg hg1) l Y).2
      | tail _ ha =>
        cases ha with
        | head => exact (CRing.mul (kRing g n hg hg1) l Z).2
        | tail _ ha => exact nomatch ha
  · intro e' he'
    cases he' with
    | head =>
      show evalK g (eqE E) (([X, Y, Z].map (CRing.mul (kRing g n hg hg1) l)).map Subtype.val) = []
      rw [← e, s]
      rfl
    | tail _ h => exact nomatch h

include hg hg1 in
/-- **A nonzero triple proportional to a point of E(K) is a point of E(K).** -/
theorem pt_prop (hnf : NF g) (E : WCurve) (X Y Z X' Y' Z' : Kt g) (hP : PtE g E [X.1, Y.1, Z.1])
    (hP' : NzK [X'.1, Y'.1, Z'.1]) (hpr : PropK g [X.1, Y.1, Z.1] [X'.1, Y'.1, Z'.1]) :
    PtE g E [X'.1, Y'.1, Z'.1] := by
  have ex : ∃ l : Kt g, X' = CRing.mul (kRing g n hg hg1) l X ∧ Y' = CRing.mul (kRing g n hg hg1) l Y ∧ Z' = CRing.mul (kRing g n hg hg1) l Z := by
    obtain ⟨a, ha, han⟩ := hP.1.2.2
    cases ha with
    | head =>
      exact MapsIn1.scale_ex g n hg hg1 hnf X Y Z X' Y' Z' X X' han (MapsIn1.ext_of g _ _ (hpr 0 0))
        (MapsIn1.ext_of g _ _ (hpr 0 1)) (MapsIn1.ext_of g _ _ (hpr 0 2))
    | tail _ h' =>
      cases h' with
      | head =>
        exact MapsIn1.scale_ex g n hg hg1 hnf X Y Z X' Y' Z' Y Y' han (MapsIn1.ext_of g _ _ (hpr 1 0))
          (MapsIn1.ext_of g _ _ (hpr 1 1)) (MapsIn1.ext_of g _ _ (hpr 1 2))
      | tail _ h'' =>
        cases h'' with
        | head =>
          exact MapsIn1.scale_ex g n hg hg1 hnf X Y Z X' Y' Z' Z Z' han (MapsIn1.ext_of g _ _ (hpr 2 0))
            (MapsIn1.ext_of g _ _ (hpr 2 1)) (MapsIn1.ext_of g _ _ (hpr 2 2))
        | tail _ h3 => exact nomatch h3
  obtain ⟨l, eX, eY, eZ⟩ := ex
  subst eX
  subst eY
  subst eZ
  exact pt_of_scale g n hg hg1 E X Y Z l hP hP'

end

end PtProp

#print axioms PtProp.homog_E
#print axioms PtProp.len_E
#print axioms PtProp.pt_of_scale
#print axioms PtProp.pt_prop
