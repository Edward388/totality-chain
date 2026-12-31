/-
  lib/TPPos.lean — T46 shared library (G931, G932, G934): coefficientwise positivity and order in the truncated ring.

  Pos: a predicate P closed under 0·1·+·× (e.g. 0 ≤ · in an ordered ring).
    cv_pos        if all values of f, g satisfy P, so does cv f g k
    CN A          all coefficients satisfy P (coefficients beyond N are 0)
    CN_add, CN_mul, CN_one, CN_zero, CN_iota, CN_X, CN_pw, CN_sum, CN_prodF
    le_mul        CN (B − A), CN C ⇒ CN (BC − AC)            (coefficientwise order is preserved by positive products)
    CN_ev         CN Y, CN A ⇒ CN (ev_Y A)                     (substitution preserves positivity)
  Basis for agent3's heat-kernel coefficient inequality (G44). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TPEval

namespace LibTPPos
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibQBinom LibJTPFinite LibQVander LibTPEval

variable {R : Type} (K : CRing R)

structure Pos (K : CRing R) where
  P : R → Prop
  zero : P K.zero
  one : P K.one
  add : ∀ a b, P a → P b → P (K.add a b)
  mul : ∀ a b, P a → P b → P (K.mul a b)

variable (Q : Pos K)

theorem cv_pos : ∀ (k : Nat) (f g : Nat → R), (∀ i, Q.P (f i)) → (∀ j, Q.P (g j)) → Q.P (cv K f g k)
  | 0, f, g, hf, hg => Q.mul _ _ (hf 0) (hg 0)
  | k + 1, f, g, hf, hg => Q.add _ _ (Q.mul _ _ (hf 0) (hg (k + 1))) (cv_pos k (fun i => f (i + 1)) g (fun i => hf (i + 1)) hg)

variable (N : Nat)

def CN (A : TP R N) : Prop := ∀ d, d ≤ N → Q.P (coeff K N A d)

theorem CN_all (A : TP R N) (h : CN K Q N A) : ∀ d, Q.P (coeff K N A d) := by
  intro d
  cases Nat.lt_or_ge N d with
  | inl hd => rw [coeff_above K N A d hd]; exact Q.zero
  | inr hd => exact h d hd

theorem CN_add (A B : TP R N) (hA : CN K Q N A) (hB : CN K Q N B) : CN K Q N ((tpR K N).add A B) := by
  intro d hd; rw [coeff_add K N _ _ d hd]; exact Q.add _ _ (hA d hd) (hB d hd)

theorem CN_mul (A B : TP R N) (hA : CN K Q N A) (hB : CN K Q N B) : CN K Q N ((tpR K N).mul A B) := by
  intro d hd; rw [coeff_mul K N _ _ d hd]
  exact cv_pos K Q d _ _ (CN_all K Q N A hA) (CN_all K Q N B hB)

theorem CN_iota (c : R) (hc : Q.P c) : CN K Q N (iota K N c) := by
  intro d hd
  show Q.P (coeff K N (build N (dl K c)) d)
  rw [coeff_build K N _ d hd]
  cases d with
  | zero => exact hc
  | succ d => exact Q.zero

theorem CN_one : CN K Q N (tpR K N).one := CN_iota K Q N K.one Q.one

theorem CN_zero : CN K Q N (tpR K N).zero := by
  intro d hd; rw [coeff_zero K N d hd]; exact Q.zero

theorem CN_X : CN K Q N (X K N) := by
  intro d hd
  show Q.P (coeff K N (build N (sh K (dl K K.one))) d)
  rw [coeff_build K N _ d hd]
  cases d with
  | zero => exact Q.zero
  | succ d => cases d with
    | zero => exact Q.one
    | succ d => exact Q.zero

theorem CN_pw (A : TP R N) (hA : CN K Q N A) : ∀ n, CN K Q N (pw (tpR K N) A n)
  | 0 => CN_one K Q N
  | n + 1 => CN_mul K Q N _ _ (CN_pw A hA n) hA

theorem CN_sum {A : Type} (F : A → TP R N) : ∀ l : List A, (∀ a, a ∈ l → CN K Q N (F a)) → CN K Q N (sum (toSemi (tpR K N)) F l)
  | [], _ => CN_zero K Q N
  | a :: l, h => CN_add K Q N _ _ (h a (List.Mem.head l)) (CN_sum F l (fun b hb => h b (List.Mem.tail a hb)))

theorem CN_prodF (f : Nat → TP R N) (hf : ∀ i, CN K Q N (f i)) : ∀ n, CN K Q N (prodF (tpR K N) f n)
  | 0 => CN_one K Q N
  | n + 1 => CN_mul K Q N _ _ (CN_prodF f hf n) (hf n)

/-- **Coefficientwise order is preserved by positive products.** CN (B − A), CN C ⇒ CN (BC − AC). -/
theorem le_mul (A B C : TP R N) (hAB : CN K Q N (sub (tpR K N) B A)) (hC : CN K Q N C) :
    CN K Q N (sub (tpR K N) ((tpR K N).mul B C) ((tpR K N).mul A C)) := by
  have e : sub (tpR K N) ((tpR K N).mul B C) ((tpR K N).mul A C) = (tpR K N).mul (sub (tpR K N) B A) C := by
    unfold sub; lib_ring
  rw [e]; exact CN_mul K Q N _ _ hAB hC

/-- **Substitution preserves positivity.** -/
theorem CN_ev (M' : Nat) (Y : TP R M') (hY : CN K Q M' Y) (A : TP R N) (hA : CN K Q N A) : CN K Q M' (ev K N M' Y A) := by
  unfold ev
  exact CN_sum K Q M' _ _ (fun d _ => CN_mul K Q M' _ _ (CN_iota K Q M' _ (CN_all K Q N A hA d)) (CN_pw K Q M' Y hY d))

end LibTPPos

#print axioms LibTPPos.cv_pos
#print axioms LibTPPos.CN_mul
#print axioms LibTPPos.CN_X
#print axioms LibTPPos.le_mul
#print axioms LibTPPos.CN_ev

#print axioms LibTPPos.CN_all
#print axioms LibTPPos.CN_add
#print axioms LibTPPos.CN_iota
#print axioms LibTPPos.CN_one
#print axioms LibTPPos.CN_zero
#print axioms LibTPPos.CN_pw
#print axioms LibTPPos.CN_sum
#print axioms LibTPPos.CN_prodF
