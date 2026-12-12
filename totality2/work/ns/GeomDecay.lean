/-
  ns/GeomDecay.lean — T37 cycle 1826 (goal G858d): geometric decay of the dissipated quantity for small data, over an
  ordered field. Sequences Z, A ≥ 0 with Z_t ≤ A_t (w ≥ 1), Q_t = νZ_t + hν²A_t, m = ν + hν², the step and smallness
  of EnstDiss (so 2Q_{t+1} + hν²A_t ≤ 2Q_t, EnstDiss.diss_step):
    q_le_mA     Q_t ≤ m·A_t
    decay_step  2m·Q_{t+1} ≤ (2ν + hν²)·Q_t
    decay       (2m)ⁿ·Q_n ≤ (2ν + hν²)ⁿ·Q_0
  ratio (2ν + hν²)/(2ν + 2hν²) < 1 per step: Q decays geometrically, i.e. like e^{−νt/2} in continuous time t = nh
  for small h. Applied at the H² level (Z := A, A := B, H2Step.h2_step) this is the discrete exponential decay of
  the H² norm of small solutions, uniformly in the truncation.
  Lean 4 core plus ns/EnstDiss, ns/EnstGronwall (pwr).
-/
import ns.EnstDiss
import ns.EnstGronwall

namespace GeomDecay
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem q_le_mA (ν h Z A : R) (hν : O.nn ν) (hZA : Le K O.toCone Z A) :
    Le K O.toCone (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A)) (K.mul (K.add ν (K.mul h (K.mul ν ν))) A) :=
  le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν hZA)
    (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) A))) ⟨K.zero, O.nn_zero, by lib_ring⟩

theorem decay_step (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (t : Nat) :
    Le K O.toCone (K.mul (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) (Q K ν h Z A (t + 1)))
      (K.mul (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) (Q K ν h Z A t)) := by
  have hm : O.nn (K.add ν (K.mul h (K.mul ν ν))) := O.nn_add _ _ hν (O.nn_mul _ _ hh (O.nn_sq ν))
  have hk : O.nn (K.mul h (K.mul ν ν)) := O.nn_mul _ _ hh (O.nn_sq ν)
  have d := EnstDiss.diss_step K O ν h c Z A hν hν0 hh hc hZ hA step small t
  have d2 := le_mul_nn K O.toCone _ _ _ hm d
  have q : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (Q K ν h Z A t)) (K.mul (K.mul h (K.mul ν ν)) (K.mul (K.add ν (K.mul h (K.mul ν ν))) (A t))) :=
    le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ hk (q_le_mA K O ν h (Z t) (A t) hν (hZA t))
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

theorem decay (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) :
    ∀ n, Le K O.toCone (K.mul (pwr K (K.mul (K.add K.one K.one) (K.add ν (K.mul h (K.mul ν ν)))) n) (Q K ν h Z A n))
      (K.mul (pwr K (K.add (K.add ν ν) (K.mul h (K.mul ν ν))) n) (Q K ν h Z A 0))
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have ih := decay ν h c Z A hν hν0 hh hc hZ hA hZA step small n
    have ds := decay_step K O ν h c Z A hν hν0 hh hc hZ hA hZA step small n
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
end GeomDecay

#print axioms GeomDecay.q_le_mA
#print axioms GeomDecay.decay_step
#print axioms GeomDecay.decay
