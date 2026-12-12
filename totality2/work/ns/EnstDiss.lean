/-
  ns/EnstDiss.lean — T37 cycle 1323 (goal G792a): the dissipated H² mass in the small-data regime, over an ordered
  field. Sequences Z_t, A_t ≥ 0, ν > 0, h, c ≥ 0, Q_t = νZ_t + hν²A_t with the enstrophy step
      Q_{t+1} ≤ νZ_t + h·c·A_t·Z_t
  (EnstStep with Σ|N|² ≤ c·A·Z). If 2c·Q_0 ≤ ν³ then
    diss_step   2Q_{t+1} + hν²A_t ≤ 2Q_t
    enst_diss   2Q_n + hν²·Σ_{t<n} A_t ≤ 2Q_0,
  so Σ_t h·A_t ≤ 2Q_0/ν²: the time-integrated H² norm is bounded (by a constant independent of the truncation once
  c = 135ι²), and a pigeonhole (EventSmall.pigeon) yields a time where A is small.

  Lean 4 core plus ns/EnstGlobal (Q, q_le, le_of_mul_le), ns/RatModel, lib/RingTac.
-/
import ns.EnstGlobal
import ns.RatModel

namespace EnstDiss
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem diss_step (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      (K.mul (K.add K.one K.one) (Q K ν h Z A t)) := by
  have nQ0 : O.nn (Q K ν h Z A 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ 0)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA 0))
  -- c·Q_0 ≤ 2c·Q_0 ≤ ν³
  have small1 : Le K O.toCone (K.mul c (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul c (Q K ν h Z A 0), O.nn_mul _ _ hc nQ0, by lib_ring⟩ small
  have hq := q_le K O ν h c Z A hν hν0 hh hc hZ hA step small1 t
  -- ν·(2c·Z_t) ≤ ν·ν²
  have hz : Le K O.toCone (K.mul ν (Z t)) (Q K ν h Z A t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
  have h2 := le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone (K.add c c) _ _ (O.nn_add _ _ hc hc) (le_trans' K O.toCone _ _ _ hz hq)) small
  have e : K.mul (K.add c c) (K.mul ν (Z t)) = K.mul ν (K.mul (K.add c c) (Z t)) := by lib_ring
  rw [e] at h2
  have hcz := le_of_mul_le K O ν _ _ hν hν0 h2
  -- h·A_t·(2cZ_t) ≤ h·A_t·ν²
  have h4 := le_mul_nn K O.toCone (K.mul h (A t)) _ _ (O.nn_mul _ _ hh (hA t)) hcz
  have st := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (K.add K.one K.one) _ _
    (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (step t))
    (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (A t)))
  refine le_trans' K O.toCone _ _ _ st ?_
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t)))) h4)
      ⟨K.zero, O.nn_zero, ?_⟩)
  · show K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
        (K.mul (K.mul h (K.mul ν ν)) (A t))) K.zero
      = K.add (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
          (K.mul (K.mul h (A t)) (K.mul (K.add c c) (Z t)))
    lib_ring
  · show K.add (K.add (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
        (K.mul (K.mul h (A t)) (K.mul ν ν))) K.zero
      = K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
    lib_ring

theorem enst_diss (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) :
    ∀ n, Le K O.toCone (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K A n)))
      (K.mul (K.add K.one K.one) (Q K ν h Z A 0))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0)) (K.mul (K.mul h (K.mul ν ν)) K.zero)) K.zero = _; lib_ring⟩
  | n + 1 => by
    have ih := enst_diss ν h c Z A hν hν0 hh hc hZ hA step small n
    have ds := diss_step K O ν h c Z A hν hν0 hh hc hZ hA step small n
    have s := le_add' K O.toCone _ _ _ _ ds (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K A n)))
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ih)
    show K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K A n) (A n)))) K.zero
      = K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (A n)))
          (K.mul (K.mul h (K.mul ν ν)) (sumN K A n))
    lib_ring

end Gen

end EnstDiss

#print axioms EnstDiss.diss_step
#print axioms EnstDiss.enst_diss
