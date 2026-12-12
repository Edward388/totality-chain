/-
  ym/VCond — T45, G56e-4b5f (a): the σ-term decrease for A(M) = M²α + β from the condition at M = S.
    cond_mono  S ≤ M, 0 ≤ α, Z^{S+1}α ≤ (1 − Z)A(S)  ⇒  Z^{M+1}α ≤ (1 − Z)A(M)
    step       Z^{S+1}α ≤ (1 − Z)A(S) (or α ≤ 0), S ≤ M, 0 ≤ A(M)  ⇒  Z^{2M+1}·A(M+1) ≤ A(M)
  (VDec.dec with a = A(M), A(M+1) = A(M) + (2M+1)α).  Lean 4 core only, no axioms.
-/
import ym.VDec
import ym.GaussMom

namespace VCond

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def A (α β : R) (M : Nat) : R := K.add (K.mul (K.mul (cN K M) (cN K M)) α) β

theorem A_succ (α β : R) (M : Nat) : A K α β (M + 1) = K.add (A K α β M) (K.mul (cN K (2 * M + 1)) α) := by
  unfold A
  rw [BinAlt.cN_succ K M, show 2 * M + 1 = M + M + 1 by lib_nat, BinAlt.cN_succ K (M + M), SU2Char.cN_add K M M]
  lib_ring

theorem sq_mono (h1 : O.le K.zero K.one) (S M : Nat) (h : S ≤ M) :
    O.le (K.mul (cN K S) (cN K S)) (K.mul (cN K M) (cN K M)) := by
  have m := GaussMom.cN_mono K O h1 S M h
  have a := O.mul_le_mul_right _ _ _ m (BDom.cnn K O h1 S)
  have b := O.mul_le_mul_right _ _ _ m (BDom.cnn K O h1 M)
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) b)

theorem cond_mono (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (α β : R)
    (hα : O.le K.zero α) (S M : Nat) (hSM : S ≤ M)
    (h : O.le (K.mul (pwR K Z (S + 1)) α) (K.mul (K.add K.one (K.neg Z)) (A K α β S))) :
    O.le (K.mul (pwR K Z (M + 1)) α) (K.mul (K.add K.one (K.neg Z)) (A K α β M)) := by
  have p := ConeBound.pw_anti K O h1 Z hZ0 hZ1 (M + 1) (S + 1) (Nat.succ_le_succ hSM)
  have a := O.mul_le_mul_right _ _ _ p hα
  have sq := sq_mono K O h1 S M hSM
  have b := O.mul_le_mul_right _ _ _ sq hα
  have b2 := O.add_le_add _ _ _ _ b (O.le_refl β)
  have c := O.mul_le_mul_right _ _ _ b2 (AltSum.le_sub K O _ _ hZ1)
  refine O.le_trans _ _ _ a (O.le_trans _ _ _ h (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_))))
  · unfold A; lib_ring
  · unfold A; lib_ring

theorem step (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (α β : R) (S M : Nat)
    (hSM : S ≤ M) (hc : O.le α K.zero ∨ O.le (K.mul (pwR K Z (S + 1)) α) (K.mul (K.add K.one (K.neg Z)) (A K α β S)))
    (hA : O.le K.zero (A K α β M)) :
    O.le (K.mul (pwR K Z (2 * M + 1)) (A K α β (M + 1))) (A K α β M) := by
  rw [A_succ]
  refine VDec.dec K O h1 Z hZ0 hZ1 M _ α hA ?_
  cases hc with
  | inl h => exact Or.inl h
  | inr h =>
    cases O.le_total α K.zero with
    | inl h' => exact Or.inl h'
    | inr h' => exact Or.inr (cond_mono K O h1 Z hZ0 hZ1 α β h' S M hSM h)

end VCond

#print axioms VCond.A_succ
#print axioms VCond.sq_mono
#print axioms VCond.cond_mono
#print axioms VCond.step
