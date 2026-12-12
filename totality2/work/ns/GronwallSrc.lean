/-
  ns/GronwallSrc.lean — T37 cycle 1764 (goal G852g, piece a): the enstrophy-difference Gronwall step with a source,
  for comparing a scheme with a perturbed one (truncation defect). Over an ordered field, Q_t = νZ_t + hν²A_t:
    one_step_src   Q_{t+1} ≤ νZ_t + h(α_tZ_t + β_tA_t) + h·S_t,  β_t ≤ ν²   ⇒   νQ_{t+1} ≤ (ν + hα_t)Q_t + νhS_t
    gronwall_src   if moreover ν + hα_t ≤ νg, 1 ≤ g, S_t ≤ S (ν ≠ 0)   ⇒   Q_n ≤ gⁿ·(Q_0 + n·hS)
  Lean 4 core plus ns/EnstGronwall, ns/ErrRec.
-/
import ns.EnstGronwall
import ns.ErrRec

namespace GronwallSrc
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem one_step_src (ν h : R) (Z A α β S : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hA : ∀ t, O.nn (A t))
    (hα : ∀ t, O.nn (α t)) (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t))))
    (t : Nat) :
    Le K O.toCone (K.mul ν (Q K ν h Z A (t + 1)))
      (K.add (K.mul (K.add ν (K.mul h (α t))) (Q K ν h Z A t)) (K.mul ν (K.mul h (S t)))) := by
  have b1 := ForceSob.le_mul_right' K O.toCone (hβ t) (hA t)
  have b2 := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (α t) (Z t))) b1)
  have s1 := le_trans' K O.toCone _ _ _ (step t)
    (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) b2)
      (le_refl' K O.toCone (K.mul h (S t))))
  have s2 := le_mul_nn K O.toCone ν _ _ hν s1
  refine le_trans' K O.toCone _ _ _ s2 ⟨K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)),
    O.nn_mul _ _ (O.nn_mul _ _ hh (hα t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t)), ?_⟩
  show K.add (K.mul ν (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (K.mul ν ν) (A t)))))
        (K.mul h (S t))))
      (K.mul (K.mul h (α t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
    = K.add (K.mul (K.add ν (K.mul h (α t))) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))
        (K.mul ν (K.mul h (S t)))
  lib_ring

theorem gronwall_src (ν h g Sb : R) (Z A α β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν g))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, Le K O.toCone (Q K ν h Z A n)
      (K.mul (pwr K g n) (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb)))) := by
  have hQ : ∀ t, O.nn (Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  apply ErrRec.rec_src K O g (K.mul h Sb) (Q K ν h Z A) hg (O.nn_mul _ _ hh hSb)
  intro t
  have o := one_step_src K O ν h Z A α β S hν hh hA hα hβ step t
  have c1 := ForceSob.le_mul_right' K O.toCone (hαg t) (hQ t)
  have c2 := le_mul_nn K O.toCone ν _ _ hν (le_mul_nn K O.toCone h _ _ hh (hS t))
  have c := le_trans' K O.toCone _ _ _ o (le_add' K O.toCone _ _ _ _ c1 c2)
  apply EnstGlobal.le_of_mul_le K O ν _ _ hν hν0
  refine le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩
  lib_ring

end Gen
end GronwallSrc

#print axioms GronwallSrc.one_step_src
#print axioms GronwallSrc.gronwall_src
