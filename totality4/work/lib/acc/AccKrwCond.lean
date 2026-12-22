/-
  lib/acc/AccKrwCond.lean — T46 shared library, P vs NP cell 5' (round 77): the conditional form of the
  composition route. LB P X says every oracle formula computing P has at least X leaves. krw_step is the open
  statement krw_acc in relational form for a sequence of functions F 0, F 1, …: a leaf lower bound X for F k gives
  A·X for F (k+1). Under it, every formula for F k has at least A^k·X0 leaves (krw_lb), and with A ≥ t^m and
  n = t^k inputs at least n^m·X0 (krw_lb_poly). This is the exact place krw_acc enters the route to S5; the rest
  (hard outer f: AccHardExists.hard_exists; projection into Sig3Lang) is unconditional.
    LB, KrwStep, krw_lb, krw_lb_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwIter
import lib.acc.AccMagDnf2

namespace LibAccKrwCond
open LibAccMagLocal LibAccMagDnf2 LibAccKrwIter

/-- every oracle formula computing P has at least X leaves. -/
def LB (O : List Bool → Bool) (P : (Nat → Bool) → Bool) (X : Nat) : Prop :=
  ∀ G : OF, (∀ x, evO O x G = P x) → X ≤ lvO G

/-- krw_acc in relational form: a lower bound X for F k gives A·X for F (k+1). -/
def KrwStep (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A : Nat) : Prop :=
  ∀ k X, LB O (F k) X → LB O (F (k + 1)) (A * X)

/-- **Iterated lower bound.** -/
theorem krw_lb (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (A X0 : Nat) (h : KrwStep O F A)
    (h0 : LB O (F 0) X0) : ∀ k, LB O (F k) (pw A k * X0)
  | 0 => fun G hG => Nat.le_trans (Nat.le_of_eq (Nat.one_mul X0)) (h0 G hG)
  | k + 1 => by
    have e : pw A (k + 1) * X0 = A * (pw A k * X0) := by
      show pw A k * A * X0 = A * (pw A k * X0)
      generalize pw A k = p
      lib_nat
    rw [e]
    exact h k _ (krw_lb O F A X0 h h0 k)

/-- **Polynomial form.** With A ≥ t^m, every formula for F k (on n = t^k inputs) has at least n^m·X0 leaves. -/
theorem krw_lb_poly (O : List Bool → Bool) (F : Nat → (Nat → Bool) → Bool) (t m A X0 : Nat) (hA : pw t m ≤ A)
    (h : KrwStep O F A) (h0 : LB O (F 0) X0) (k : Nat) : LB O (F k) (pw (pw t k) m * X0) := fun G hG => by
  rw [← pw_pw t m k]
  exact Nat.le_trans (Nat.mul_le_mul_right X0 (pw_le _ _ hA k)) (krw_lb O F A X0 h h0 k G hG)

end LibAccKrwCond

#print axioms LibAccKrwCond.krw_lb
#print axioms LibAccKrwCond.krw_lb_poly
