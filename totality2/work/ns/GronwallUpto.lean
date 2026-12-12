/-
  ns/GronwallUpto.lean — T37 (goal G859c2g, piece b1): discrete Gronwall with a source on a finite window, over an
  ordered ring. The hypotheses of GronwallSource.gronwall_src (coefficient bounds and the step inequality) are asked
  only for t < n; the conclusion
    gronwall_upto   ν^T·Q_T ≤ (ν + hα)^T·(Q_0 + T·h·S)   for T ≤ n
  holds on the window. This is what the large-data local bounds (H2LargeAll: Z_t ≤ Zb, A_t ≤ Aa only for t ≤ n) feed
  into the truncation Cauchy estimate (TruncCauchy) — same proof as gronwall_src.

  Lean 4 core plus ns/GronwallSource.
-/
import ns.GronwallSource

namespace GronwallUpto
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem gronwall_upto (ν h α S : R) (Z A αs β Ss : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hα : O.nn α) (hS : O.nn S)
    (hA : ∀ t, O.nn (A t)) (n : Nat) (hαs : ∀ t, t < n → O.nn (αs t)) (hαle : ∀ t, t < n → Le K O.toCone (αs t) α)
    (hSs : ∀ t, t < n → O.nn (Ss t)) (hSle : ∀ t, t < n → Le K O.toCone (Ss t) S)
    (hβ : ∀ t, t < n → Le K O.toCone (β t) (K.mul ν ν))
    (hZ : ∀ t, O.nn (Z t))
    (step : ∀ t, t < n → Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (αs t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (Ss t)))) :
    ∀ T, T ≤ n → Le K O.toCone (K.mul (pwr K ν T) (Q K ν h Z A T))
      (K.mul (pwr K (K.add ν (K.mul h α)) T) (K.add (Q K ν h Z A 0) (K.mul (castN K T) (K.mul h S))))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.one _) K.zero = K.mul K.one (K.add _ (K.mul K.zero _)); lib_ring⟩
  | T + 1, hT => by
    have hTn : T < n := hT
    have ih := gronwall_upto ν h α S Z A αs β Ss hν hh hα hS hA n hαs hαle hSs hSle hβ hZ step T (Nat.le_of_lt hTn)
    have hQ : O.nn (Q K ν h Z A T) := O.nn_add _ _ (O.nn_mul _ _ hν (hZ T)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA T))
    -- one step: νQ_{T+1} ≤ (ν + hα)Q_T + hνS
    have b1 := ForceSob.le_mul_right' K O.toCone (hβ T hTn) (hA T)
    have a1 := ForceSob.le_mul_right' K O.toCone (hαle T hTn) (hZ T)
    have c1 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ a1 b1)
    have s1 := le_trans' K O.toCone _ _ _ (step T hTn) (le_add' K O.toCone _ _ _ _
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z T))) c1)
      (le_mul_nn K O.toCone h _ _ hh (hSle T hTn)))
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
    have pm := GronwallSource.pwr_mono K O ν (K.add ν (K.mul h α)) hν ⟨K.mul h α, O.nn_mul _ _ hh hα, rfl⟩ (T + 1)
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

end GronwallUpto

#print axioms GronwallUpto.gronwall_upto
