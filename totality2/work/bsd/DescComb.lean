/-
  bsd/DescComb.lean — T39 goal G906a4-3b⁷: the descent step in the squared-height form used by bsd/TorStep,
  bsd/TorStep2 and bsd/DblBound (M bounds u², d⁴, i.e. M plays H²). Over any cone:
    chain4M   X² ≤ a·Y, Y² ≤ b·M  ⇒  X⁴ ≤ a²b·M
    desc_M    x ≤ K·y, K + 1 ≤ y  ⇒  x + y ≤ y²
  With X = u_R (or d_R²), Y = N′ (the reduced numerator of x(2R) = x(P + T)), a = 8n⁴ (bsd/DblBound) and b = the
  translation constant (bsd/TorStep, TorStep2), this reads H(R)⁴ ≤ K·H(P)² with K = 64n⁸·b, and for H(P)² ≥ K + 1
  it gives H(R)⁴ < H(P)⁴: the naive height strictly drops along the halving chain until it is below a constant.
  Lean 4 core plus ns/DyadicLarge, lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace DescComb
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem chain4M (X Y M a b : R) (h1 : Le K P (K.mul X X) (K.mul a Y)) (h2 : Le K P (K.mul Y Y) (K.mul b M)) :
    Le K P (K.mul (K.mul X X) (K.mul X X)) (K.mul (K.mul (K.mul a a) b) M) := by
  cases h1 with
  | intro d hd =>
    have s1 : Le K P (K.mul (K.mul X X) (K.mul X X)) (K.mul (K.mul a Y) (K.mul a Y)) := by
      refine ⟨K.add (K.mul (K.add (K.mul X X) (K.mul X X)) d) (K.mul d d),
        P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ (P.nn_sq X) (P.nn_sq X)) hd.1) (P.nn_sq d), ?_⟩
      rw [← hd.2]
      lib_ring
    have s2 := le_mul_nn K P (K.mul a a) _ _ (P.nn_sq a) h2
    have e1 : K.mul (K.mul a Y) (K.mul a Y) = K.mul (K.mul a a) (K.mul Y Y) := by lib_ring
    have e2 : K.mul (K.mul a a) (K.mul b M) = K.mul (K.mul (K.mul a a) b) M := by lib_ring
    rw [e1] at s1
    rw [e2] at s2
    exact le_trans' K P _ _ _ s1 s2

theorem desc_M (x y c : R) (h1 : Le K P x (K.mul c y)) (h2 : Le K P (K.add c K.one) y) (hy : P.nn y) :
    Le K P (K.add x y) (K.mul y y) := by
  have a := le_add' K P _ _ _ _ h1 (le_refl' K P y)
  have b := le_mul_nn K P y _ _ hy h2
  have e1 : K.add (K.mul c y) y = K.mul y (K.add c K.one) := by lib_ring
  rw [e1] at a
  exact le_trans' K P _ _ _ a b

end Gen
end DescComb

#print axioms DescComb.chain4M
#print axioms DescComb.desc_M
