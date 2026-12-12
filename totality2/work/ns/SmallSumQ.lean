/-
  ns/SmallSumQ.lean — T37 (goal G859c2-s3g): in the small-data regime the hypothesis of ns/GoodRun / ns/QWindows
  holds: with the enstrophy step and 2c·Q₀ ≤ ν³ (ns/EnstDiss) and a bound ν·Σ_{t<n} Z_t ≤ E on the enstrophy sum
  (the energy dissipation), Σ_{t<n} Q_t ≤ E + 2Q₀ for every n. So the large-data chain hypothesis Σ Q ≤ S is
  exactly what the small-data theory supplies, and what is missing for large data.
    sum_split     Σ Q = ν·Σ Z + hν²·Σ A
    small_sumQ    Σ_{t<n} Q_t ≤ E + 2Q₀
  Lean 4 core plus ns/EnstDiss.
-/
import ns.EnstDiss

namespace SmallSumQ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal EnstDiss

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_split (ν h : R) (Z A : Nat → R) : ∀ n,
    sumN K (Q K ν h Z A) n = K.add (K.mul ν (sumN K Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K A n))
  | 0 => by
    show K.zero = K.add (K.mul ν K.zero) (K.mul (K.mul h (K.mul ν ν)) K.zero)
    lib_ring
  | n + 1 => by
    have ih := sum_split ν h Z A n
    show K.add (sumN K (Q K ν h Z A) n) (Q K ν h Z A n)
      = K.add (K.mul ν (K.add (sumN K Z n) (Z n))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K A n) (A n)))
    rw [ih]
    show K.add (K.add (K.mul ν (sumN K Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K A n)))
        (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (A n)))
      = K.add (K.mul ν (K.add (sumN K Z n) (Z n))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K A n) (A n)))
    lib_ring

/-- **Σ Q is bounded for small data.** -/
theorem small_sumQ (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν)))
    (E : R) (hZs : ∀ n, Le K O.toCone (K.mul ν (sumN K Z n)) E) (n : Nat) :
    Le K O.toCone (sumN K (Q K ν h Z A) n) (K.add E (K.mul (K.add K.one K.one) (Q K ν h Z A 0))) := by
  rw [sum_split]
  have d := enst_diss K O ν h c Z A hν hν0 hh hc hZ hA step small n
  have hQn : O.nn (K.mul (K.add K.one K.one) (Q K ν h Z A n)) :=
    O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hν)) (hA n)))
  have hA' : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K A n)) (K.mul (K.add K.one K.one) (Q K ν h Z A 0)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h Z A n), hQn, by lib_ring⟩ d
  exact le_add' K O.toCone _ _ _ _ (hZs n) hA'

end Gen

end SmallSumQ

#print axioms SmallSumQ.sum_split
#print axioms SmallSumQ.small_sumQ
