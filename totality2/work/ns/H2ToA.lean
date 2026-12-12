/-
  ns/H2ToA.lean — T37 (goal G859c2g, piece a): from the H² energy bound to an H² bound, over an ordered field with
  inverses. If ν > 0 (nonnegative, nonzero), h, ε, B ≥ 0 and νA + hεB ≤ X, then
    a_of_E   A ≤ X·ν⁻¹,
  the bound Aa (large truncation) and Ab (small truncation) that TruncRate.trunc_cauchy needs, from H2LargeAll.

  Lean 4 core plus ns/H2LargeExplicit.
-/
import ns.H2LargeExplicit

namespace H2ToA
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include O mul_inv in
/-- **νA + hεB ≤ X ⇒ A ≤ X/ν** -/
theorem a_of_E (ν h ε A B X : R) (h10 : K.one ≠ K.zero) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hε : O.nn ε) (hB : O.nn B)
    (hE : Le K O.toCone (K.add (K.mul ν A) (K.mul (K.mul h ε) B)) X) : Le K O.toCone A (K.mul X (inv ν)) := by
  have s1 : Le K O.toCone (K.mul ν A) X :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.mul h ε) B, O.nn_mul _ _ (O.nn_mul _ _ hh hε) hB, rfl⟩ hE
  have hi := H2LargeExplicit.inv_nn K O inv mul_inv ν h10 hν hν0
  have s2 := le_mul_nn K O.toCone (inv ν) _ _ hi s1
  have m := mul_inv ν hν0
  have e1 : K.mul (inv ν) (K.mul ν A) = A := by
    calc K.mul (inv ν) (K.mul ν A) = K.mul (K.mul ν (inv ν)) A := by lib_ring
      _ = A := by rw [m]; lib_ring
  have e2 : K.mul (inv ν) X = K.mul X (inv ν) := by lib_ring
  rw [e1, e2] at s2
  exact s2

end Gen

end H2ToA

#print axioms H2ToA.a_of_E
