/-
  ns/H2Small.lean — T37 goal G795-C2s: the H² time sum of the scheme for small data, uniform in the truncation, over
  an ordered field. With the enstrophy step of EnstGlobal, Q_{t+1} ≤ νZ_t + hc·A_tZ_t (Q_t = νZ_t + hν²A_t), and the
  doubled smallness 2c·Q_0 ≤ ν³:
    tele       Φ_{t+1} + y_t ≤ Φ_t for all t  ⇒  Φ_n + Σ_{t<n} y_t ≤ Φ_0
    small_h2   Φ_n + Σ_{t<n} hν²A_{t+1} ≤ Φ_0,   Φ_t = νZ_t + Q_t
  so ν²·Σ_{t<n} hA_{t+1} ≤ 2νZ_0 + hν²A_0 for every n: the H² time sum that the window closeness of RateSum needs
  (EA) is bounded by the data alone for small data.
  Lean 4 core plus ns/GoodSum (xs), ns/EnstGlobal (z_small).
-/
import ns.GoodSum

namespace H2Small
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal GoodSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem tele (Φ y : Nat → R) (st : ∀ t, Le K O.toCone (K.add (Φ (t + 1)) (y t)) (Φ t)) :
    ∀ n, Le K O.toCone (K.add (Φ n) (xs K y n)) (Φ 0)
  | 0 => ⟨K.zero, O.nn_zero, by
      show K.add (K.add (Φ 0) K.zero) K.zero = Φ 0
      lib_ring⟩
  | n + 1 => by
    have a := le_add' K O.toCone _ _ _ _ (st n) (le_refl' K O.toCone (xs K y n))
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ a (tele Φ y st n))
    show K.add (K.add (Φ (n + 1)) (K.add (y n) (xs K y n))) K.zero = K.add (K.add (Φ (n + 1)) (y n)) (xs K y n)
    generalize Φ (n + 1) = p
    generalize y n = q
    generalize xs K y n = s
    lib_ring

/-- **Small data: the H² time sum is bounded by the data.** -/
theorem small_h2 (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (small2 : Le K O.toCone (K.mul (K.add c c) (Q K ν h Z A 0)) (K.mul ν (K.mul ν ν))) (n : Nat) :
    Le K O.toCone (K.add (K.add (K.mul ν (Z n)) (Q K ν h Z A n))
        (xs K (fun t => K.mul (K.mul h (K.mul ν ν)) (A (t + 1))) n))
      (K.add (K.mul ν (Z 0)) (Q K ν h Z A 0)) := by
  have hcc : O.nn (K.add c c) := O.nn_add _ _ hc hc
  have step2 : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.add c c)) (K.mul (A t) (Z t)))) := by
    intro t
    refine le_trans' K O.toCone _ _ _ (step t) ⟨K.mul (K.mul h c) (K.mul (A t) (Z t)),
      O.nn_mul _ _ (O.nn_mul _ _ hh hc) (O.nn_mul _ _ (hA t) (hZ t)), ?_⟩
    generalize A t = a
    generalize Z t = z
    lib_ring
  apply tele K O (fun t => K.add (K.mul ν (Z t)) (Q K ν h Z A t)) (fun t => K.mul (K.mul h (K.mul ν ν)) (A (t + 1)))
  intro t
  have b := z_small K O ν h (K.add c c) Z A hν hν0 hh hcc hZ hA step2 small2 t
  have b' := le_mul_nn K O.toCone (K.mul h (A t)) _ _ (O.nn_mul _ _ hh (hA t)) b
  have a := le_add' K O.toCone _ _ _ _ (step t) (step t)
  have m := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.add (K.mul ν (Z t)) (K.mul ν (Z t)))) b'
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ a
    (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)))
  · show K.add (K.add (K.add (K.mul ν (Z (t + 1))) (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A (t + 1)))))
        (K.mul (K.mul h (K.mul ν ν)) (A (t + 1)))) K.zero
      = K.add (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A (t + 1))))
          (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h (K.mul ν ν)) (A (t + 1))))
    generalize Z (t + 1) = z
    generalize A (t + 1) = a
    lib_ring
  · show K.add (K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t))))
        (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t))))) K.zero
      = K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (A t)) (K.mul (K.add c c) (Z t)))
    generalize Z t = z
    generalize A t = a
    lib_ring
  · show K.add (K.add (K.add (K.mul ν (Z t)) (K.mul ν (Z t))) (K.mul (K.mul h (A t)) (K.mul ν ν))) K.zero
      = K.add (K.mul ν (Z t)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
    generalize Z t = z
    generalize A t = a
    lib_ring

end Gen
end H2Small

#print axioms H2Small.tele
#print axioms H2Small.small_h2
