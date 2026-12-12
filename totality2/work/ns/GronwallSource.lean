/-
  ns/GronwallSource.lean — T37 cycle 1043 (goal G684, piece a): discrete Gronwall with a source, constant
  coefficients, over an ordered ring. With Q_t = νZ_t + hν²A_t, A_t ≥ 0, β_t ≤ ν², 0 ≤ α_t ≤ α, 0 ≤ S_t ≤ S:
    step:  νZ_{t+1} + hν²A_{t+1} ≤ νZ_t + h(α_t Z_t + β_t A_t) + h S_t
    ⇒      ν^T · Q_T ≤ (ν + hα)^T · (Q_0 + T·h·S)                          (gronwall_src)
  Used for the restriction of a large-truncation solution against the small-truncation solution, where S is the
  truncation error energy (TruncBound) and Q_0 = 0.

  Lean 4 core plus ns/EnstGronwall (pwr, one-step pattern), ns/EnstGlobal (Q).
-/
import ns.EnstGronwall

namespace GronwallSource
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem pwr_mono (x y : R) (hx : O.nn x) (hxy : Le K O.toCone x y) : ∀ n, Le K O.toCone (pwr K x n) (pwr K y n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have ih := pwr_mono x y hx hxy n
    have hy : O.nn y := by
      cases hxy with
      | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hx hd.1
    have m1 := ForceSob.le_mul_right' K O.toCone hxy (pwr_nn K O x hx n)
    have m2 := le_mul_nn K O.toCone y _ _ hy ih
    exact le_trans' K O.toCone _ _ _ m1 m2

theorem gronwall_src (ν h α S : R) (Z A αs β Ss : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hα : O.nn α) (hS : O.nn S)
    (hA : ∀ t, O.nn (A t)) (hαs : ∀ t, O.nn (αs t)) (hαle : ∀ t, Le K O.toCone (αs t) α)
    (hSs : ∀ t, O.nn (Ss t)) (hSle : ∀ t, Le K O.toCone (Ss t) S) (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hZ : ∀ t, O.nn (Z t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (αs t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (Ss t)))) :
    ∀ T, Le K O.toCone (K.mul (pwr K ν T) (Q K ν h Z A T))
      (K.mul (pwr K (K.add ν (K.mul h α)) T) (K.add (Q K ν h Z A 0) (K.mul (castN K T) (K.mul h S))))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one _) K.zero = K.mul K.one (K.add _ (K.mul K.zero _)); lib_ring⟩
  | T + 1 => by
    have ih := gronwall_src ν h α S Z A αs β Ss hν hh hα hS hA hαs hαle hSs hSle hβ hZ step T
    have hQ : O.nn (Q K ν h Z A T) := O.nn_add _ _ (O.nn_mul _ _ hν (hZ T)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA T))
    -- one step: νQ_{T+1} ≤ (ν + hα)Q_T + hνS
    have b1 := ForceSob.le_mul_right' K O.toCone (hβ T) (hA T)
    have a1 := ForceSob.le_mul_right' K O.toCone (hαle T) (hZ T)
    have c1 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ a1 b1)
    have s1 := le_trans' K O.toCone _ _ _ (step T) (le_add' K O.toCone _ _ _ _
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z T))) c1)
      (le_mul_nn K O.toCone h _ _ hh (hSle T)))
    have s2 := le_mul_nn K O.toCone ν _ _ hν s1
    have os : Le K O.toCone (K.mul ν (Q K ν h Z A (T + 1)))
        (K.add (K.mul (K.add ν (K.mul h α)) (Q K ν h Z A T)) (K.mul ν (K.mul h S))) := by
      refine le_trans' K O.toCone _ _ _ s2 ⟨K.mul (K.mul h α) (K.mul (K.mul h (K.mul ν ν)) (A T)),
        O.nn_mul _ _ (O.nn_mul _ _ hh hα) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA T)), ?_⟩
      show K.add (K.mul ν (K.add (K.add (K.mul ν (Z T)) (K.mul h (K.add (K.mul α (Z T)) (K.mul (K.mul ν ν) (A T))))) (K.mul h S)))
          (K.mul (K.mul h α) (K.mul (K.mul h (K.mul ν ν)) (A T)))
        = K.add (K.mul (K.add ν (K.mul h α)) (K.add (K.mul ν (Z T)) (K.mul (K.mul h (K.mul ν ν)) (A T)))) (K.mul ν (K.mul h S))
      lib_ring
    -- ν^{T+1}Q_{T+1} ≤ (ν+hα)·ν^T Q_T + ν^{T+1} hS ≤ (ν+hα)^{T+1}(Q_0 + T hνS) + (ν+hα)^{T+1} hνS
    have hνα : O.nn (K.add ν (K.mul h α)) := O.nn_add _ _ hν (O.nn_mul _ _ hh hα)
    have m1 := le_mul_nn K O.toCone (pwr K ν T) _ _ (pwr_nn K O ν hν T) os
    have pm := pwr_mono K O ν (K.add ν (K.mul h α)) hν ⟨K.mul h α, O.nn_mul _ _ hh hα, rfl⟩ (T + 1)
    have hhS : O.nn (K.mul h S) := O.nn_mul _ _ hh hS
    have src := ForceSob.le_mul_right' K O.toCone pm hhS
    have main := le_mul_nn K O.toCone (K.add ν (K.mul h α)) _ _ hνα ih
    have e0 : K.mul (pwr K ν (T + 1)) (Q K ν h Z A (T + 1)) = K.mul (pwr K ν T) (K.mul ν (Q K ν h Z A (T + 1))) := by
      show K.mul (K.mul ν (pwr K ν T)) _ = _; lib_ring
    rw [e0]
    refine le_trans' K O.toCone _ _ _ m1 ?_
    have e1 : K.mul (pwr K ν T) (K.add (K.mul (K.add ν (K.mul h α)) (Q K ν h Z A T)) (K.mul ν (K.mul h S)))
        = K.add (K.mul (K.add ν (K.mul h α)) (K.mul (pwr K ν T) (Q K ν h Z A T))) (K.mul (pwr K ν (T + 1)) (K.mul h S)) := by
      show _ = K.add _ (K.mul (K.mul ν (pwr K ν T)) _); lib_ring
    rw [e1]
    refine le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ main src) ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul (K.add ν (K.mul h α)) (K.mul (pwr K (K.add ν (K.mul h α)) T)
        (K.add (Q K ν h Z A 0) (K.mul (castN K T) (K.mul h S)))))
        (K.mul (K.mul (K.add ν (K.mul h α)) (pwr K (K.add ν (K.mul h α)) T)) (K.mul h S))) K.zero
      = K.mul (K.mul (K.add ν (K.mul h α)) (pwr K (K.add ν (K.mul h α)) T))
        (K.add (Q K ν h Z A 0) (K.mul (K.add K.one (castN K T)) (K.mul h S)))
    lib_ring

end Gen

end GronwallSource

#print axioms GronwallSource.pwr_mono
#print axioms GronwallSource.gronwall_src
