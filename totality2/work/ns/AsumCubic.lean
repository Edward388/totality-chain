/-
  ns/AsumCubic.lean — T37 (goal G859c2-s3i, exact form (1)): telescoping the enstrophy step
      Q_{t+1} ≤ ν·Z_t + h·c·A_t·Z_t,      Q_t = ν·Z_t + h·ν²·A_t,
  gives for every n, any data and truncation,
      ν·Z_n + h·ν²·Σ_{t<n} A_{t+1} ≤ ν·Z_0 + h·c·Σ_{t<n} A_t·Z_t,
  so the open bound on h·ν²·Σ A (G859c2-s3i) is equivalent, up to A_0, to a bound on the cubic sum h·c·Σ A_t·Z_t.
    asum_cubic
  Lean 4 core plus ns/EnstGlobal.
-/
import ns.EnstGlobal

namespace AsumCubic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem le_of_eq3 (x y : R) (e : x = y) : Le K O.toCone x y := ⟨K.zero, O.nn_zero, by rw [e]; lib_ring⟩

/-- **The telescoped enstrophy step.** -/
theorem asum_cubic (ν h c : R) (Z A : Nat → R)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t))))) :
    ∀ n, Le K O.toCone (K.add (K.mul ν (Z n)) (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
      (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (sumN K (fun t => K.mul (A t) (Z t)) n)))
  | 0 => ⟨K.zero, O.nn_zero, by
      show K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h (K.mul ν ν)) K.zero)) K.zero
        = K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) K.zero)
      lib_ring⟩
  | n + 1 => by
    have ih := asum_cubic ν h c Z A step n
    have s := le_add' K O.toCone _ _ _ _ (step n)
      (le_refl' K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n)))
    have s2 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul (K.mul h c) (K.mul (A n) (Z n))))
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
      (le_trans' K O.toCone _ _ _ s (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_)
        (le_trans' K O.toCone _ _ _ s2 (le_of_eq3 K O _ _ ?_))))
    · show K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1))))
        = K.add (K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (A (n + 1))))
            (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => A (t + 1)) n))
      lib_ring
    · lib_ring
    · show K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (sumN K (fun t => K.mul (A t) (Z t)) n)))
          (K.mul (K.mul h c) (K.mul (A n) (Z n)))
        = K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (K.add (sumN K (fun t => K.mul (A t) (Z t)) n) (K.mul (A n) (Z n))))
      lib_ring

end Ring

end AsumCubic

#print axioms AsumCubic.le_of_eq3
#print axioms AsumCubic.asum_cubic
