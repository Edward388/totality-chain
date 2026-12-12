/-
  ns/WindowA.lean — T37 (goal G859c2g, piece c1): the window H² bound in the form TruncRateUpto needs, over an
  ordered field with inverses. If for every t ≤ n
    νA_t + hεB_t ≤ E_0 + t·h·D       (H2LargeAll; h, D ≥ 0, ε, B_t ≥ 0)
  then for every t ≤ n
    window_a   A_t ≤ (E_0 + n·h·D)·ν⁻¹,
  a single constant Aa on the whole window (t·h·D ≤ n·h·D).

  Lean 4 core plus ns/H2ToA.
-/
import ns.H2ToA

namespace WindowA
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one)

include O mul_inv in
/-- **One H² constant on the window.** -/
theorem window_a (ν h ε D E0 : R) (A B : Nat → R) (h10 : K.one ≠ K.zero) (hν : O.nn ν) (hν0 : ν ≠ K.zero)
    (hh : O.nn h) (hε : O.nn ε) (hD : O.nn D) (hB : ∀ t, O.nn (B t)) (n : Nat)
    (hE : ∀ t, t ≤ n → Le K O.toCone (K.add (K.mul ν (A t)) (K.mul (K.mul h ε) (B t)))
      (K.add E0 (K.mul (castN K t) (K.mul h D)))) :
    ∀ t, t ≤ n → Le K O.toCone (A t) (K.mul (K.add E0 (K.mul (castN K n) (K.mul h D))) (inv ν)) := by
  intro t ht
  have c := RatModel.cast_mono K O.toCone _ _ ht
  have m := ForceSob.le_mul_right' K O.toCone c (O.nn_mul _ _ hh hD)
  have X := le_trans' K O.toCone _ _ _ (hE t ht) (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone E0) m)
  exact H2ToA.a_of_E K O inv mul_inv ν h ε (A t) (B t) _ h10 hν hν0 hh hε (hB t) X

end Gen

end WindowA

#print axioms WindowA.window_a
