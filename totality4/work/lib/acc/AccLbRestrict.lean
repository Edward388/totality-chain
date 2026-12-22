/-
  lib/acc/AccLbRestrict.lean — T46 shared library, P vs NP cell 5' (round 83): restriction transfer for the leaf
  lower bound LB of AccKrwCond. If substituting constants or variables (a map ρ into Bool ⊕ Nat) turns P into Q,
  then a leaf lower bound for Q is one for P (lb_restrict, via subst / ev_subst / lv_subst); lower bounds are
  closed under negation (lb_neg) and under lowering (lb_mono). These are the moves of rounds 78–79 (block
  restriction of f∘g), stated once for every target.
    lb_mono, lb_neg, lb_restrict
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwCond
import lib.acc.AccSig3OF

namespace LibAccLbRestrict
open LibAccMagLocal LibAccMagDnf2 LibAccKrwCond LibAccSig3OF LibAccBinCnf

theorem lb_mono (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (X Y : Nat) (hXY : X ≤ Y) (h : LB O P Y) :
    LB O P X := fun G hG => Nat.le_trans hXY (h G hG)

/-- **Negation.** A formula for ¬P gives one for P with the same leaves. -/
theorem lb_neg (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (X : Nat) (h : LB O P X) :
    LB O (fun x => !P x) X := fun G hG => by
  have hG' : ∀ x, evO O x (.neg G) = P x := fun x => by
    show (!evO O x G) = P x
    show (!evO O x G) = P x
    rw [hG x]
    show (!(!P x)) = P x
    cases P x <;> rfl
  exact h (.neg G) hG'

/-- **Restriction.** If P restricted by ρ is Q, a leaf lower bound for Q is a leaf lower bound for P. -/
theorem lb_restrict (O : List Bool → Bool) (P Q : (Nat → Bool) → Bool) (ρ : Nat → Bool ⊕ Nat) (X : Nat)
    (hρ : ∀ x, P (fun j => fillB x (ρ j)) = Q x) (h : LB O Q X) : LB O P X := fun G hG => by
  have hs : ∀ x, evO O x (subst ρ G) = Q x := fun x => by
    rw [ev_subst O ρ x G, hG]
    exact hρ x
  exact Nat.le_trans (h (subst ρ G) hs) (lv_subst ρ G)

end LibAccLbRestrict

#print axioms LibAccLbRestrict.lb_mono
#print axioms LibAccLbRestrict.lb_neg
#print axioms LibAccLbRestrict.lb_restrict
