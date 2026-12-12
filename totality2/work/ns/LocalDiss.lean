/-
  ns/LocalDiss.lean — T37 cycle 1357 (goal G805a): the dissipated H² mass on the large-data local window, abstract
  form, over an ordered field. Hypotheses of EnstLocal.local_bound with the cutoff choice tightened to
  2c₂Zb ≤ ν²; D = h·c₁·Zb². Then for every t ≤ n
    local_diss   2Q_t + hν²·Σ_{j<t} A_j ≤ 2Q_0 + 2t·D,
  so on the window n·h ≤ (νZb − Q_0)/(c₁Zb²) the time-integrated H² norm is bounded by constants independent of the
  truncation (no smallness of the data).

  Lean 4 core plus ns/EnstLocal (local_bound, sq_mono), ns/EnstGlobal (le_of_mul_le).
-/
import ns.EnstLocal

namespace LocalDiss
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstLocal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem local_diss (ν h c1 c2 Zb : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hc1 : O.nn c1) (hc2 : O.nn c2) (hZb : O.nn Zb) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul c1 (K.mul (Z t) (Z t))) (K.mul c2 (K.mul (A t) (Z t)))))))
    (choice2 : Le K O.toCone (K.mul (K.add c2 c2) Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h (K.mul c1 (K.mul Zb Zb))))) (K.mul ν Zb)) :
    ∀ t, t ≤ n → Le K O.toCone
      (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A t)) (K.mul (K.mul h (K.mul ν ν)) (sumN K A t)))
      (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0))
        (K.mul (K.add K.one K.one) (K.mul (castN K t) (K.mul h (K.mul c1 (K.mul Zb Zb))))))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0)) (K.mul (K.mul h (K.mul ν ν)) K.zero)) K.zero
        = K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0)) (K.mul (K.add K.one K.one) (K.mul K.zero (K.mul h (K.mul c1 (K.mul Zb Zb)))))
      lib_ring⟩
  | t + 1, ht => by
    have ih := local_diss ν h c1 c2 Zb Z A hν hν0 hh hc1 hc2 hZb hZ hA step choice2 n budget t (Nat.le_of_succ_le ht)
    have choice : Le K O.toCone (K.mul c2 Zb) (K.mul ν ν) :=
      le_trans' K O.toCone _ _ _ ⟨K.mul c2 Zb, O.nn_mul _ _ hc2 hZb, by lib_ring⟩ choice2
    have lb := local_bound K O ν h c1 c2 Zb Z A hν hν0 hh hc1 hc2 hZb hZ hA step choice n budget t (Nat.le_of_succ_le ht)
    have hD : O.nn (K.mul h (K.mul c1 (K.mul Zb Zb))) := O.nn_mul _ _ hh (O.nn_mul _ _ hc1 (O.nn_sq Zb))
    have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n (Nat.le_of_succ_le ht)) hD
    have q1 := le_trans' K O.toCone _ _ _ lb (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tn) budget)
    have hz : Le K O.toCone (K.mul ν (Z t)) (Q K ν h Z A t) :=
      ⟨K.mul (K.mul h (K.mul ν ν)) (A t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t), rfl⟩
    have zt : Le K O.toCone (Z t) Zb := le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q1)
    -- 2c₁Z² ≤ 2c₁Zb²,  2c₂AZ ≤ ν²A
    have s1 := le_mul_nn K O.toCone c1 _ _ hc1 (sq_mono K O _ _ (hZ t) hZb zt)
    have c2z := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.add c2 c2) _ _ (O.nn_add _ _ hc2 hc2) zt) choice2
    have s2 := le_mul_nn K O.toCone (A t) _ _ (hA t) c2z
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have st2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two (step t)
    -- 2Q_{t+1} + hν²A_t ≤ 2Q_t + 2D
    have one : Le K O.toCone
        (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
        (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A t)) (K.mul (K.add K.one K.one) (K.mul h (K.mul c1 (K.mul Zb Zb))))) := by
      have a1 := le_add' K O.toCone _ _ _ _ st2 (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (A t)))
      have a2 := le_mul_nn K O.toCone (K.add h h) _ _ (O.nn_add _ _ hh hh) s1
      have a3 := le_mul_nn K O.toCone h _ _ hh s2
      refine le_trans' K O.toCone _ _ _ a1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ a2 a3)
          (le_refl' K O.toCone (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t))))) ⟨K.zero, O.nn_zero, ?_⟩))
      · show K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t))
            (K.mul h (K.add (K.mul c1 (K.mul (Z t) (Z t))) (K.mul c2 (K.mul (A t) (Z t)))))))
            (K.mul (K.mul h (K.mul ν ν)) (A t))) K.zero
          = K.add (K.add (K.mul (K.add h h) (K.mul c1 (K.mul (Z t) (Z t)))) (K.mul h (K.mul (A t) (K.mul (K.add c2 c2) (Z t)))))
              (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
        lib_ring
      · show K.add (K.add (K.add (K.mul (K.add h h) (K.mul c1 (K.mul Zb Zb))) (K.mul h (K.mul (A t) (K.mul ν ν))))
            (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (K.mul ν ν)) (A t)))) K.zero
          = K.add (K.mul (K.add K.one K.one) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))
              (K.mul (K.add K.one K.one) (K.mul h (K.mul c1 (K.mul Zb Zb))))
        lib_ring
    have s := le_add' K O.toCone _ _ _ _ one (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K A t)))
    have ih' := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul (K.add K.one K.one) (K.mul h (K.mul c1 (K.mul Zb Zb)))))
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ ih' ⟨K.zero, O.nn_zero, ?_⟩)))
    · show K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K A t) (A t)))) K.zero = _
      generalize Q K ν h Z A (t + 1) = q1'
      generalize Q K ν h Z A t = q0'
      lib_ring
    · generalize Q K ν h Z A t = q0'
      lib_ring
    · show K.add (K.add (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0))
          (K.mul (K.add K.one K.one) (K.mul (castN K t) (K.mul h (K.mul c1 (K.mul Zb Zb))))))
          (K.mul (K.add K.one K.one) (K.mul h (K.mul c1 (K.mul Zb Zb))))) K.zero
        = K.add (K.mul (K.add K.one K.one) (Q K ν h Z A 0))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one (castN K t)) (K.mul h (K.mul c1 (K.mul Zb Zb)))))
      generalize Q K ν h Z A 0 = q00
      generalize castN K t = ct
      lib_ring

end Gen

end LocalDiss

#print axioms LocalDiss.local_diss
