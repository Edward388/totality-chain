/-
  ns/EnstGronwall.lean — T37 cycle 1033 (goal G671, piece c): product-form discrete Gronwall for the difference
  enstrophy, over an ordered ring. With Q_t = νZ_t + hν²A_t, A_t, α_t, h, ν ≥ 0 and β_t ≤ ν²:
    step:  νZ_{t+1} + hν²A_{t+1} ≤ νZ_t + h(α_t Z_t + β_t A_t)
    ⇒      ν^T · Q_T ≤ Π_{t<T} (ν + hα_t) · Q_0          (diff_gronwall)
  (one step: νQ_{t+1} ≤ νQ_t + hα_t·νZ_t ≤ (ν + hα_t)Q_t). For two solutions of the Galerkin scheme, ForceDiff gives
  α_t ≈ ι²(C₁Z(a_t) + A(b_t)) and β_t ≈ ι²C₂Z(a_t), so the difference is controlled by its initial value with a
  factor independent of the truncation.

  Lean 4 core plus ns/EnstGlobal (Q), ns/ForceSob (le_mul_right'), ns/RatModel (nn_one'), lib/RingTac.
-/
import ns.EnstGlobal
import ns.ForceSob
import ns.RatModel

namespace EnstGronwall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

def prodN (f : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (f n) (prodN f n)

def pwr (x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul x (pwr x n)

theorem prod_nn (f : Nat → R) (hf : ∀ n, O.nn (f n)) : ∀ n, O.nn (prodN K f n)
  | 0 => RatModel.nn_one' K O.toCone
  | n + 1 => O.nn_mul _ _ (hf n) (prod_nn f hf n)

theorem pwr_nn (x : R) (hx : O.nn x) : ∀ n, O.nn (pwr K x n)
  | 0 => RatModel.nn_one' K O.toCone
  | n + 1 => O.nn_mul _ _ hx (pwr_nn x hx n)

theorem one_step (ν h : R) (Z A α β : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hA : ∀ t, O.nn (A t))
    (hα : ∀ t, O.nn (α t)) (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t)))))) (t : Nat) :
    Le K O.toCone (K.mul ν (Q K ν h Z A (t + 1))) (K.mul (K.add ν (K.mul h (α t))) (Q K ν h Z A t)) := by
  -- β A ≤ ν² A
  have b1 := ForceSob.le_mul_right' K O.toCone (hβ t) (hA t)
  have b2 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (α t) (Z t))) b1)
  have s1 := le_trans' K O.toCone _ _ _ (step t) (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) b2)
  -- times ν
  have s2 := le_mul_nn K O.toCone ν _ _ hν s1
  refine le_trans' K O.toCone _ _ _ s2 ⟨K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)),
    O.nn_mul _ _ (O.nn_mul _ _ hh (hα t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t)), ?_⟩
  show K.add (K.mul ν (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (K.mul ν ν) (A t))))))
      (K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
    = K.mul (K.add ν (K.mul h (α t))) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
  lib_ring

theorem diff_gronwall (ν h : R) (Z A α β : Nat → R) (hν : O.nn ν) (hh : O.nn h)
    (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t)) (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t)))))) :
    ∀ T, Le K O.toCone (K.mul (pwr K ν T) (Q K ν h Z A T))
      (K.mul (prodN K (fun t => K.add ν (K.mul h (α t))) T) (Q K ν h Z A 0))
  | 0 => by
    show Le K O.toCone (K.mul K.one _) (K.mul K.one _)
    exact le_refl' K O.toCone _
  | T + 1 => by
    have ih := diff_gronwall ν h Z A α β hν hh hA hα hβ step T
    have os := one_step K O ν h Z A α β hν hh hA hα hβ step T
    -- ν^{T+1} Q_{T+1} = ν^T (ν Q_{T+1}) ≤ ν^T (ν + hα_T) Q_T = (ν + hα_T)(ν^T Q_T) ≤ (ν + hα_T) P_T Q_0
    have m1 := le_mul_nn K O.toCone (pwr K ν T) _ _ (pwr_nn K O ν hν T) os
    have m2 := le_mul_nn K O.toCone (K.add ν (K.mul h (α T))) _ _ (O.nn_add _ _ hν (O.nn_mul _ _ hh (hα T))) ih
    have e1 : K.mul (pwr K ν (T + 1)) (Q K ν h Z A (T + 1)) = K.mul (pwr K ν T) (K.mul ν (Q K ν h Z A (T + 1))) := by
      show K.mul (K.mul ν (pwr K ν T)) _ = _; lib_ring
    have e2 : K.mul (pwr K ν T) (K.mul (K.add ν (K.mul h (α T))) (Q K ν h Z A T))
        = K.mul (K.add ν (K.mul h (α T))) (K.mul (pwr K ν T) (Q K ν h Z A T)) := by lib_ring
    have e3 : K.mul (K.add ν (K.mul h (α T))) (K.mul (prodN K (fun t => K.add ν (K.mul h (α t))) T) (Q K ν h Z A 0))
        = K.mul (prodN K (fun t => K.add ν (K.mul h (α t))) (T + 1)) (Q K ν h Z A 0) := by
      show _ = K.mul (K.mul (K.add ν (K.mul h (α T))) (prodN K (fun t => K.add ν (K.mul h (α t))) T)) _; lib_ring
    rw [e1]; rw [e2] at m1; rw [e3] at m2
    exact le_trans' K O.toCone _ _ _ m1 m2

end Gen

end EnstGronwall

#print axioms EnstGronwall.one_step
#print axioms EnstGronwall.diff_gronwall
