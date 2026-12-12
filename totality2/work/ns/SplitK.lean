/-
  ns/SplitK.lean — T37 cycle 1113 (goal G717, piece c1): the Young splitting used to accumulate the step-size defect,
  over any commutative ring with a nonnegative cone (any k, weights μ_r ≥ 0):
    split_k      k(X + Y)² ≤ k(1 + k)X² + (1 + k)Y²        ((1+k)(kX² + Y²) − k(X+Y)² = (kX − Y)²)
    split_k_sum  k·Σ_r μ_r|X_r + Y_r|² ≤ k(1 + k)·Σ_r μ_r|X_r|² + (1 + k)·Σ_r μ_r|Y_r|²
  With X = (Lipschitz part), Y = (defect D_n): the error recursion k·E_{n+1} ≤ k(1+k)·L·E_n + (1+k)·|D_n|².

  Lean 4 core plus ns/EnstDiff (add3), ns/ForceBound (lsum_le), lib/RingTac.
-/
import ns.EnstDiff

namespace SplitK
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem split_k (k X Y : R) :
    Le K P (K.mul k (K.mul (K.add X Y) (K.add X Y)))
      (K.add (K.mul (K.mul k (K.add K.one k)) (K.mul X X)) (K.mul (K.add K.one k) (K.mul Y Y))) :=
  ⟨K.mul (K.add (K.mul k X) (K.neg Y)) (K.add (K.mul k X) (K.neg Y)), P.nn_sq _, by lib_ring⟩

theorem split_k3 (k : R) (X Y : V3 R) :
    Le K P (K.mul k (dot3 K (add3 K X Y) (add3 K X Y)))
      (K.add (K.mul (K.mul k (K.add K.one k)) (dot3 K X X)) (K.mul (K.add K.one k) (dot3 K Y Y))) := by
  have cx := split_k K P k X.x Y.x
  have cy := split_k K P k X.y Y.y
  have cz := split_k K P k X.z Y.z
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  refine le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩ (le_trans' K P _ _ _ s ⟨K.zero, P.nn_zero, ?_⟩)
  · show K.add (K.mul k (K.add (K.add (K.mul (K.add X.x Y.x) (K.add X.x Y.x)) (K.mul (K.add X.y Y.y) (K.add X.y Y.y)))
      (K.mul (K.add X.z Y.z) (K.add X.z Y.z)))) K.zero = _
    lib_ring
  · show _ = K.add (K.mul (K.mul k (K.add K.one k)) (K.add (K.add (K.mul X.x X.x) (K.mul X.y X.y)) (K.mul X.z X.z)))
      (K.mul (K.add K.one k) (K.add (K.add (K.mul Y.x Y.x) (K.mul Y.y Y.y)) (K.mul Y.z Y.z)))
    lib_ring

theorem split_k_sum (l : List I) (k : R) (μ : I → R) (hμ : ∀ r, P.nn (μ r)) (X Y : I → V3 R) :
    Le K P (K.mul k (lsum K (fun r => K.mul (μ r) (dot3 K (add3 K (X r) (Y r)) (add3 K (X r) (Y r)))) l))
      (K.add (K.mul (K.mul k (K.add K.one k)) (lsum K (fun r => K.mul (μ r) (dot3 K (X r) (X r))) l))
        (K.mul (K.add K.one k) (lsum K (fun r => K.mul (μ r) (dot3 K (Y r) (Y r))) l))) := by
  have t := lsum_le K P _ _ (fun r => le_mul_nn K P (μ r) _ _ (hμ r) (split_k3 K P k (X r) (Y r))) l
  refine le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, ?_⟩ (le_trans' K P _ _ _ t ⟨K.zero, P.nn_zero, ?_⟩)
  · rw [add_zero', ← lsum_mul_left]
    exact lsum_ext K _ _ (fun r => by lib_ring) l
  · rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    exact lsum_ext K _ _ (fun r => by lib_ring) l

end Gen

end SplitK

#print axioms SplitK.split_k
#print axioms SplitK.split_k3
#print axioms SplitK.split_k_sum
