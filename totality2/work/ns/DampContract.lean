/-
  ns/DampContract.lean — T37 cycle 1830 (goal G858a, piece 2): strict contraction of the enstrophy difference, over an
  ordered field. With Q_t = νZ_t + hν²A_t, Z_t ≤ A_t, α_t ≥ 0 and the difference step
      Q_{t+1} ≤ νZ_t + h(α_tZ_t + β_tA_t)   (ForcedDiffStep with zero defect),
  if 2(α_t + β_t) ≤ ν² then
    contr_diss  2Q_{t+1} + hν²A_t ≤ 2Q_t
    geo_step    2m·Q_{t+1} ≤ (2ν + hν²)·Q_t,   m = ν + hν²           (as GeomDecay, from any such dissipation)
    geo         (2m)ⁿ·Q_n ≤ (2ν + hν²)ⁿ·Q_0
  so two runs of the scheme approach each other geometrically: the factor that absorbs the (1 + k) of SplitK in the
  step-size comparison.
  Lean 4 core plus ns/GeomDecay.
-/
import ns.GeomDecay

namespace DampContract
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem contr_diss (ν h α β Z A Z' A' : R) (hh : O.nn h) (hα : O.nn α) (hA : O.nn A)
    (hZA : Le K O.toCone Z A) (hab : Le K O.toCone (K.mul (K.add K.one K.one) (K.add α β)) (K.mul ν ν))
    (step : Le K O.toCone (K.add (K.mul ν Z') (K.mul (K.mul h (K.mul ν ν)) A'))
      (K.add (K.mul ν Z) (K.mul h (K.add (K.mul α Z) (K.mul β A))))) :
    Le K O.toCone (K.add (K.mul (K.add K.one K.one) (K.add (K.mul ν Z') (K.mul (K.mul h (K.mul ν ν)) A')))
        (K.mul (K.mul h (K.mul ν ν)) A))
      (K.mul (K.add K.one K.one) (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have s2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two step
  have b1 := le_mul_nn K O.toCone α _ _ hα hZA
  have b2 := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) h) _ _ (O.nn_mul _ _ two hh)
    (le_add' K O.toCone _ _ _ _ b1 (le_refl' K O.toCone (K.mul β A)))
  have b3 := le_mul_nn K O.toCone (K.mul h A) _ _ (O.nn_mul _ _ hh hA) hab
  have c := le_add' K O.toCone _ _ _ _ s2 (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) A))
  refine le_trans' K O.toCone _ _ _ c (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _
      (le_refl' K O.toCone (K.mul (K.add K.one K.one) (K.mul ν Z))) (le_trans' K O.toCone _ _ _ b2
        (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ b3)))
      (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) A))) ⟨K.zero, O.nn_zero, ?_⟩))
  · show K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.mul ν Z) (K.mul h (K.add (K.mul α Z) (K.mul β A)))))
        (K.mul (K.mul h (K.mul ν ν)) A)) K.zero
      = K.add (K.add (K.mul (K.add K.one K.one) (K.mul ν Z))
          (K.mul (K.mul (K.add K.one K.one) h) (K.add (K.mul α Z) (K.mul β A)))) (K.mul (K.mul h (K.mul ν ν)) A)
    lib_ring
  · show K.add (K.mul (K.mul (K.add K.one K.one) h) (K.add (K.mul α A) (K.mul β A))) K.zero
      = K.mul (K.mul h A) (K.mul (K.add K.one K.one) (K.add α β))
    lib_ring
  · show K.add (K.add (K.add (K.mul (K.add K.one K.one) (K.mul ν Z)) (K.mul (K.mul h A) (K.mul ν ν)))
        (K.mul (K.mul h (K.mul ν ν)) A)) K.zero
      = K.mul (K.add K.one K.one) (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A))
    lib_ring

theorem geo_step (ν h : R) (Z A : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (diss : ∀ t, Le K O.toCone (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      (K.mul (K.add K.one K.one) (Q K ν h Z A t))) (t : Nat) :
    Le K O.toCone (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1)))
      (K.mul (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) (Q K ν h Z A t)) := by
  have hm : O.nn (K.add ν (K.mul h (K.mul ν ν))) := O.nn_add _ _ hν (O.nn_mul _ _ hh (O.nn_sq ν))
  have hk : O.nn (K.mul h (K.mul ν ν)) := O.nn_mul _ _ hh (O.nn_sq ν)
  have d := diss t
  have d2 := le_mul_nn K O.toCone _ _ _ hm d
  have q : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (Q K ν h Z A t)) (K.mul (K.mul h (K.mul ν ν)) (K.mul (K.add ν (K.mul h (K.mul ν ν))) (A t))) :=
    le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ hk (GeomDecay.q_le_mA K O ν h (Z t) (A t) hν (hZA t))
  have e1 : K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.mul (K.add ν (K.mul h (K.mul ν ν))) (A t)))) K.zero
      = K.mul (K.add ν (K.mul h (K.mul ν ν))) (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A t))) := by
    generalize Q K ν h Z A (t + 1) = Q1
    lib_ring
  have s2 := le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1)))) q)
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, e1⟩ d2)
  obtain ⟨e, he, hee⟩ := s2
  refine ⟨e, he, ?_⟩
  calc K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1))) e
      = K.add (K.add (K.add (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (Q K ν h Z A t))) e) (K.neg (K.mul (K.mul h (K.mul ν ν)) (Q K ν h Z A t))) := by
        generalize Q K ν h Z A (t + 1) = Q1
        generalize Q K ν h Z A t = Q0
        lib_ring
    _ = K.add (K.mul (K.add ν (K.mul h (K.mul ν ν))) (K.mul (K.add K.one K.one) (Q K ν h Z A t))) (K.neg (K.mul (K.mul h (K.mul ν ν)) (Q K ν h Z A t))) := by rw [hee]
    _ = K.mul (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) (Q K ν h Z A t) := by
        generalize Q K ν h Z A t = Q0
        lib_ring

theorem geo (ν h : R) (Z A : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (diss : ∀ t, Le K O.toCone (K.add (K.mul (K.add K.one K.one) (Q K ν h Z A (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      (K.mul (K.add K.one K.one) (Q K ν h Z A t))) :
    ∀ n, Le K O.toCone (K.mul (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n) (Q K ν h Z A n))
      (K.mul (pwr K (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) n) (Q K ν h Z A 0))
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have ih := geo ν h Z A hν hh hZA diss n
    have ds := geo_step K O ν h Z A hν hh hZA diss n
    have hk : O.nn (K.mul h (K.mul ν ν)) := O.nn_mul _ _ hh (O.nn_sq ν)
    have nb : O.nn (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) := O.nn_add _ _ (O.nn_add _ _ hν hν) hk
    have nm : O.nn (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) :=
      O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (O.nn_add _ _ hν hk)
    have a := le_mul_nn K O.toCone (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n) _ _
      (pwr_nn K O _ nm n) ds
    have b := le_mul_nn K O.toCone (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) _ _ nb ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ a
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ b ⟨K.zero, O.nn_zero, ?_⟩)))
    · show K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n)) (Q K ν h Z A (n + 1))) K.zero
        = K.mul (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n) (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (n + 1)))
      generalize Q K ν h Z A (n + 1) = Q1
      generalize pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n = P
      lib_ring
    · generalize Q K ν h Z A n = Qn
      generalize pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n = P
      lib_ring
    · show K.add (K.mul (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) (K.mul (pwr K (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) n) (Q K ν h Z A 0))) K.zero
        = K.mul (K.mul (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) (pwr K (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) n)) (Q K ν h Z A 0)
      generalize Q K ν h Z A 0 = Q0
      generalize pwr K (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) n = P
      lib_ring

end Gen
end DampContract

#print axioms DampContract.contr_diss
#print axioms DampContract.geo_step
#print axioms DampContract.geo
