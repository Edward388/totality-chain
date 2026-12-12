/-
  lang/MonicUniq — a monic polynomial is not a zero divisor at the top, over any commutative ring (LGL P2d-0, T4,
  Tr23f-3g, K5a: deciding irreducibility modulo ℓ^(N+1) by division with remainder by a monic candidate). For
  G = g ++ [1] (degree r = g.length) and any list s:
      if every coefficient of s·G of index ≥ r vanishes, then s = 0 coefficientwise              (monic_zero)
  (induction on s: the high coefficients of (c :: s)·G are those of s·G shifted, and the coefficient of index r is
  c + (s·G)_(r−1)). Consequently s·G = 0 at the top forces s·G = 0 everywhere (monic_mul_zero), so the quotient
  and the remainder of a division by a monic polynomial are unique in any ring, e.g. ℤ/ℓ^k.
    monic_zero, monic_mul_zero
  Lean 4 core plus lang/NormCoprime; proofs by hand (lib_ring), no axioms.
-/
import lang.NormCoprime

namespace MonicUniq

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_zero_l)

section
variable {R : Type} (K : CRing R)

/-- **s · (g ++ [1]) vanishing in degrees ≥ deg G − 1 forces s = 0.** -/
theorem monic_zero (g : List R) : ∀ s : List R,
    (∀ i, g.length ≤ i → coef K (mulR K s (g ++ [K.one])) i = K.zero) → ∀ i, coef K s i = K.zero
  | [], _, i => by cases i <;> rfl
  | c :: s, h, i => by
    have h' : ∀ i, g.length ≤ i → coef K (mulR K s (g ++ [K.one])) i = K.zero := fun i hi => by
      have e := h (i + 1) (Nat.le_succ_of_le hi)
      rw [show mulR K (c :: s) (g ++ [K.one]) = addR K (scal K c (g ++ [K.one])) (K.zero :: mulR K s (g ++ [K.one]))
        from rfl, coef_add, coef_scal, NormCoprime.coef_app_gt K K.one g (i + 1) (Nat.lt_succ_of_le hi)] at e
      calc coef K (mulR K s (g ++ [K.one])) i
          = K.add (K.mul c K.zero) (coef K (K.zero :: mulR K s (g ++ [K.one])) (i + 1)) := by
            show _ = K.add (K.mul c K.zero) (coef K (mulR K s (g ++ [K.one])) i)
            lib_ring
        _ = K.zero := e
    have ih := monic_zero g s h'
    have hz : ∀ j, coef K (mulR K s (g ++ [K.one])) j = K.zero := fun j =>
      mul_zero_l K (g ++ [K.one]) s (fun k => ih k) j
    cases i with
    | succ i => exact ih i
    | zero =>
      show c = K.zero
      have e := h g.length (Nat.le_refl _)
      rw [show mulR K (c :: s) (g ++ [K.one]) = addR K (scal K c (g ++ [K.one])) (K.zero :: mulR K s (g ++ [K.one]))
        from rfl, coef_add, coef_scal, NormCoprime.coef_app_len K K.one g] at e
      have hz2 : ∀ n, coef K (K.zero :: mulR K s (g ++ [K.one])) n = K.zero := fun n => by
        cases n with
        | zero => rfl
        | succ n => exact hz n
      rw [hz2] at e
      calc c = K.add (K.mul c K.one) K.zero := by lib_ring
        _ = K.zero := e

/-- **then the whole product vanishes.** -/
theorem monic_mul_zero (g s : List R)
    (h : ∀ i, g.length ≤ i → coef K (mulR K s (g ++ [K.one])) i = K.zero) :
    ∀ i, coef K (mulR K s (g ++ [K.one])) i = K.zero :=
  fun i => mul_zero_l K (g ++ [K.one]) s (fun k => monic_zero K g s h k) i

end

end MonicUniq

#print axioms MonicUniq.monic_zero
#print axioms MonicUniq.monic_mul_zero
