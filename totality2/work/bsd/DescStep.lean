/-
  bsd/DescStep.lean — T39 goal G906a4-3 (combination step): the height bounds of the halving chain give a strict decrease
  for large heights, over any commutative ring with a positive cone.
  With H = H(P), H′ = H(R) for a halving R (2R = P, or 2R = P + T with T ∈ E[2]):
      H′² ≤ 8n⁴·H(2R)              (bsd/DblLow, bsd/GcdDbl2)
      H(P + T)² ≤ C₁·H(P)²         (bsd/TorHeight)
  so H′⁴ ≤ K·H² with K = 64n⁸·C₁. Then
      K + 1 ≤ H²   ⇒   H′⁴ + H² ≤ H⁴,
  i.e. H′⁴ < H⁴ (H ≠ 0): the height strictly drops while H² > K, and the points with H² ≤ K form a finite box.
    chain4      X² ≤ aY, Y² ≤ bZ²  ⇒  X⁴ ≤ a²b·Z²
    desc_le     X⁴ ≤ K·Y², K + 1 ≤ Y²  ⇒  X⁴ + Y² ≤ Y⁴
  Lean 4 core plus NSChain (Cone, Le), ns/DyadicLarge, lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace DescStep
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

/-- X² ≤ aY and Y² ≤ bZ² give X⁴ ≤ a²b·Z² (no sign hypotheses: (aY)² − (X²)² = 2X²d + d² with d = aY − X², and a² ≥ 0). -/
theorem chain4 (X Y Z a b : R)
    (h1 : Le K P (K.mul X X) (K.mul a Y)) (h2 : Le K P (K.mul Y Y) (K.mul b (K.mul Z Z))) :
    Le K P (K.mul (K.mul X X) (K.mul X X)) (K.mul (K.mul (K.mul a a) b) (K.mul Z Z)) := by
  -- (X²)² ≤ (aY)²: from X² ≤ aY with both sides ≥ 0
  cases h1 with
  | intro d hd =>
    have s1 : Le K P (K.mul (K.mul X X) (K.mul X X)) (K.mul (K.mul a Y) (K.mul a Y)) := by
      refine ⟨K.add (K.mul (K.add (K.mul X X) (K.mul X X)) d) (K.mul d d),
        P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ (P.nn_sq X) (P.nn_sq X)) hd.1) (P.nn_sq d), ?_⟩
      rw [← hd.2]
      lib_ring
    have s2 := le_mul_nn K P (K.mul a a) _ _ (P.nn_sq a) h2
    have e1 : K.mul (K.mul a Y) (K.mul a Y) = K.mul (K.mul a a) (K.mul Y Y) := by lib_ring
    have e2 : K.mul (K.mul a a) (K.mul b (K.mul Z Z)) = K.mul (K.mul (K.mul a a) b) (K.mul Z Z) := by lib_ring
    rw [e1] at s1
    rw [e2] at s2
    exact le_trans' K P _ _ _ s1 s2

/-- X⁴ ≤ K·Y² and K + 1 ≤ Y² give X⁴ + Y² ≤ Y⁴. -/
theorem desc_le (X Y c : R) (h1 : Le K P (K.mul (K.mul X X) (K.mul X X)) (K.mul c (K.mul Y Y)))
    (h2 : Le K P (K.add c K.one) (K.mul Y Y)) :
    Le K P (K.add (K.mul (K.mul X X) (K.mul X X)) (K.mul Y Y)) (K.mul (K.mul Y Y) (K.mul Y Y)) := by
  have a := le_add' K P _ _ _ _ h1 (le_refl' K P (K.mul Y Y))
  have b := le_mul_nn K P (K.mul Y Y) _ _ (P.nn_sq Y) h2
  have e1 : K.add (K.mul c (K.mul Y Y)) (K.mul Y Y) = K.mul (K.mul Y Y) (K.add c K.one) := by lib_ring
  rw [e1] at a
  exact le_trans' K P _ _ _ a b

end Gen
end DescStep

#print axioms DescStep.chain4
#print axioms DescStep.desc_le
