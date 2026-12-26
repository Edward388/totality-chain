/-
  lib/acc/AccKrwCondD.lean — T46 shared library, P vs NP cell 5' (round 1432): the depth-bounded form of the
  composition route. LBd O P X d says every oracle formula of depth at most d computing P has at least X leaves;
  KrwStepD is the composition step for depth-bounded formulas (the step may use more depth on the way down: a bound
  at depth d + c for F (k+1) comes from a bound at depth d for F k). This is weaker than KrwStep (all depths), and
  bounded depth is all the S5 route needs, since a formula family from InAccD has fixed depth.
    LBd, KrwStepD, lbd_of_lb    the depth-bounded statements; an unbounded bound restricts to every depth
    krw_lbD, krw_lb_polyD       iterated bound A^k X0 at depth d (needs the step at depths d, d + c, ...)
    stepD_of_step               KrwStep  =>  KrwStepD at every depth (so KH implies its depth-bounded form)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwCond
import lib.acc.AccMagDeg

namespace LibAccKrwCondD
open LibAccMagLocal LibAccMagDnf2 LibAccMagDeg LibAccKrwCond LibAccKrwIter

/-- every oracle formula of depth at most d computing P has at least X leaves. -/
def LBd (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (X d : Nat) : Prop :=
  ∀ G : OF, dpO G ≤ d → (∀ x, evO O x G = P x) → X ≤ lvO G

theorem lbd_of_lb (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (X d : Nat) (h : LB O P X) : LBd O P X d :=
  fun G _ hG => h G hG

/-- the depth-bounded composition step: a bound for F k at depth d gives A X for F (k+1) at depth d (same depth). -/
def KrwStepD (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A d : Nat) : Prop :=
  ∀ k X, LBd O (F k) X d → LBd O (F (k + 1)) (A * X) d

theorem stepD_of_step (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A d : Nat) (h : KrwStep O F A)
    (hall : ∀ k X, LBd O (F k) X d → LB O (F k) X) : KrwStepD O F A d :=
  fun k X hX => lbd_of_lb O (F (k + 1)) (A * X) d (h k X (hall k X hX))

/-- **Iterated depth-bounded lower bound.** -/
theorem krw_lbD (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A X0 d : Nat) (h : KrwStepD O F A d)
    (h0 : LBd O (F 0) X0 d) : ∀ k, LBd O (F k) (pw A k * X0) d
  | 0 => fun G hd hG => Nat.le_trans (Nat.le_of_eq (Nat.one_mul X0)) (h0 G hd hG)
  | k + 1 => by
    have e : pw A (k + 1) * X0 = A * (pw A k * X0) := by
      show pw A k * A * X0 = A * (pw A k * X0)
      generalize pw A k = p
      lib_nat
    rw [e]
    exact h k _ (krw_lbD O F A X0 d h h0 k)

/-- **Polynomial form at bounded depth.** With A >= t^m, every depth-d formula for F k has at least (t^k)^m X0 leaves. -/
theorem krw_lb_polyD (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (t m A X0 d : Nat) (hA : pw t m ≤ A)
    (h : KrwStepD O F A d) (h0 : LBd O (F 0) X0 d) (k : Nat) : LBd O (F k) (pw (pw t k) m * X0) d := fun G hd hG => by
  rw [← pw_pw t m k]
  exact Nat.le_trans (Nat.mul_le_mul_right X0 (pw_le _ _ hA k)) (krw_lbD O F A X0 d h h0 k G hd hG)

end LibAccKrwCondD

#print axioms LibAccKrwCondD.lbd_of_lb
#print axioms LibAccKrwCondD.stepD_of_step
#print axioms LibAccKrwCondD.krw_lbD
#print axioms LibAccKrwCondD.krw_lb_polyD
