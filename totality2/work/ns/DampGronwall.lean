/-
  ns/DampGronwall.lean — T37 cycle 1806 (goal G857a): the enstrophy-difference recursion without exponential growth,
  over an ordered ring. With Q_t = νZ_t + hν²A_t and the step of GronwallSrc / ForcedDiffStep,
      Q_{t+1} ≤ νZ_t + h(α_tZ_t + β_tA_t) + h·S_t,
  if Z_t ≤ A_t (w ≥ 1 on integer modes, EnstH2.Z_le_A) and α_t + β_t ≤ ν², then
    damp_step   Q_{t+1} ≤ Q_t + h·S_t
    damp_all    S_t ≤ Sb  ⇒  Q_n ≤ Q_0 + n·h·Sb
  — the dissipation hν²A absorbs the whole Lipschitz term, so the comparison constants grow linearly in time.
  Lean 4 core plus ns/EnstGlobal (Q, le_mul_nn).
-/
import ns.EnstGlobal

namespace DampGronwall
open DetChain NSChain DyadicSmallGlobal DyadicLarge LibRing EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem damp_step (ν h α β S Z A Z' A' : R) (hh : O.nn h) (hα : O.nn α) (hA : O.nn A)
    (hZA : Le K O.toCone Z A) (hab : Le K O.toCone (K.add α β) (K.mul ν ν))
    (step : Le K O.toCone (K.add (K.mul ν Z') (K.mul (K.mul h (K.mul ν ν)) A'))
      (K.add (K.add (K.mul ν Z) (K.mul h (K.add (K.mul α Z) (K.mul β A)))) (K.mul h S))) :
    Le K O.toCone (K.add (K.mul ν Z') (K.mul (K.mul h (K.mul ν ν)) A'))
      (K.add (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A)) (K.mul h S)) := by
  have b1 := le_mul_nn K O.toCone α _ _ hα hZA
  have b2 := le_add' K O.toCone _ _ _ _ b1 (le_refl' K O.toCone (K.mul β A))
  have b3 := le_mul_nn K O.toCone A _ _ hA hab
  have b4 : Le K O.toCone (K.add (K.mul α Z) (K.mul β A)) (K.mul A (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ b2 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ b3)
  have b5 := le_mul_nn K O.toCone h _ _ hh b4
  refine le_trans' K O.toCone _ _ _ step (le_trans' K O.toCone _ _ _
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν Z)) b5)
      (le_refl' K O.toCone (K.mul h S))) ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

theorem damp_all (ν h Sb : R) (Z A α β S : Nat → R) (hh : O.nn h) (hα : ∀ t, O.nn (α t))
    (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (hab : ∀ t, Le K O.toCone (K.add (α t) (β t)) (K.mul ν ν)) (hS : ∀ t, Le K O.toCone (S t) Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, Le K O.toCone (Q K ν h Z A n) (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (Q K ν h Z A 0) K.zero = K.add (Q K ν h Z A 0) (K.mul K.zero (K.mul h Sb)); lib_ring⟩
  | n + 1 => by
    have d := damp_step K O ν h (α n) (β n) (S n) (Z n) (A n) (Z (n + 1)) (A (n + 1)) hh (hα n) (hA n) (hZA n)
      (hab n) (step n)
    have ih := damp_all ν h Sb Z A α β S hh hα hA hZA hab hS step n
    have c := le_add' K O.toCone _ _ _ _ ih (le_mul_nn K O.toCone h _ _ hh (hS n))
    refine le_trans' K O.toCone _ _ _ d (le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) (K.mul h Sb)) K.zero
      = K.add (Q K ν h Z A 0) (K.mul (K.add K.one (castN K n)) (K.mul h Sb))
    lib_ring

end Gen
end DampGronwall

#print axioms DampGronwall.damp_step
#print axioms DampGronwall.damp_all
