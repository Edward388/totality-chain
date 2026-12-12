/-
  ns/TruncTri.lean — T37 cycle 1788 (goal G852l): the triangle step for the truncation Cauchy modulus. For fields
  u, v, w on a mode list L and Q(x) = νZ(x) + hν²A(x) of a difference:
    tri3      |u − w|² ≤ 2|u − v|² + 2|w − v|²   (remainder |u − 2v + w|²)
    tri_W     the same for Σ_L W|·|² with any weight W ≥ 0
    tri_Q     Q(u − w) ≤ 2Q(u − v) + 2Q(w − v)
    tri_eps   ν^T·Q(u − v) ≤ ε, ν^T·Q(w − v) ≤ ε  ⇒  ν^T·Q(u − w) ≤ 4ε
  With TruncEps (v = the coarse R-scheme, u, w = restrictions of two fine truncations with the same low modes)
  the restricted fine truncations are within 4/(j+1) of each other: the Cauchy property in the fine truncation.
  Lean 4 core plus ns/TruncEps.
-/
import ns.TruncEps

namespace TruncTri
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem tri3 (u v w : V3 R) :
    Le K O.toCone (dot3 K (sub3 K u w) (sub3 K u w))
      (K.add (K.mul (two' K) (dot3 K (sub3 K u v) (sub3 K u v))) (K.mul (two' K) (dot3 K (sub3 K w v) (sub3 K w v)))) := by
  refine ⟨K.add (K.add
      (K.mul (K.add (K.add u.x w.x) (K.neg (K.add v.x v.x))) (K.add (K.add u.x w.x) (K.neg (K.add v.x v.x))))
      (K.mul (K.add (K.add u.y w.y) (K.neg (K.add v.y v.y))) (K.add (K.add u.y w.y) (K.neg (K.add v.y v.y)))))
      (K.mul (K.add (K.add u.z w.z) (K.neg (K.add v.z v.z))) (K.add (K.add u.z w.z) (K.neg (K.add v.z v.z)))),
    O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _), ?_⟩
  show K.add (K.add (K.add (K.mul (K.add u.x (K.neg w.x)) (K.add u.x (K.neg w.x)))
        (K.mul (K.add u.y (K.neg w.y)) (K.add u.y (K.neg w.y)))) (K.mul (K.add u.z (K.neg w.z)) (K.add u.z (K.neg w.z))))
      (K.add (K.add
        (K.mul (K.add (K.add u.x w.x) (K.neg (K.add v.x v.x))) (K.add (K.add u.x w.x) (K.neg (K.add v.x v.x))))
        (K.mul (K.add (K.add u.y w.y) (K.neg (K.add v.y v.y))) (K.add (K.add u.y w.y) (K.neg (K.add v.y v.y)))))
        (K.mul (K.add (K.add u.z w.z) (K.neg (K.add v.z v.z))) (K.add (K.add u.z w.z) (K.neg (K.add v.z v.z)))))
    = K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add u.x (K.neg v.x)) (K.add u.x (K.neg v.x)))
          (K.mul (K.add u.y (K.neg v.y)) (K.add u.y (K.neg v.y)))) (K.mul (K.add u.z (K.neg v.z)) (K.add u.z (K.neg v.z)))))
        (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add w.x (K.neg v.x)) (K.add w.x (K.neg v.x)))
          (K.mul (K.add w.y (K.neg v.y)) (K.add w.y (K.neg v.y)))) (K.mul (K.add w.z (K.neg v.z)) (K.add w.z (K.neg v.z)))))
  lib_ring

theorem tri_W (W : I → R) (hW : ∀ p, O.nn (W p)) (u v w : I → V3 R) (L : List I) :
    Le K O.toCone (lsum K (fun p => K.mul (W p) (dot3 K (dF K u w p) (dF K u w p))) L)
      (K.add (K.mul (two' K) (lsum K (fun p => K.mul (W p) (dot3 K (dF K u v p) (dF K u v p))) L))
        (K.mul (two' K) (lsum K (fun p => K.mul (W p) (dot3 K (dF K w v p) (dF K w v p))) L))) := by
  have s := lsum_le K O.toCone _ _ (fun p => le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (W p) _ _ (hW p) (tri3 K O (u p) (v p) (w p)))
    (⟨K.zero, O.nn_zero, (by lib_ring : K.add (K.mul (W p) (K.add (K.mul (two' K) (dot3 K (dF K u v p) (dF K u v p)))
        (K.mul (two' K) (dot3 K (dF K w v p) (dF K w v p))))) K.zero
      = K.add (K.mul (two' K) (K.mul (W p) (dot3 K (dF K u v p) (dF K u v p))))
        (K.mul (two' K) (K.mul (W p) (dot3 K (dF K w v p) (dF K w v p)))))⟩)) L
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at s
  exact s

theorem tri_Q (ν h : R) (hν : O.nn ν) (hh : O.nn h) (kz : I → Mode) (L : List I) (u v w : Nat → I → V3 R) (T : Nat) :
    Le K O.toCone (Q K ν h (fun t => Zl K kz L (dF K (u t) (w t))) (fun t => Al K kz L (dF K (u t) (w t))) T)
      (K.add (K.mul (two' K) (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) T))
        (K.mul (two' K) (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) T))) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  have z := tri_W K O (wt K kz) hw (u T) (v T) (w T) L
  have a := tri_W K O (fun p => K.mul (wt K kz p) (wt K kz p)) (fun p => O.nn_sq _) (u T) (v T) (w T) L
  have c := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν z)
    (le_mul_nn K O.toCone (K.mul h (K.mul ν ν)) _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) a)
  refine le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (K.add (K.mul (two' K) (Zl K kz L (dF K (u T) (v T)))) (K.mul (two' K) (Zl K kz L (dF K (w T) (v T))))))
      (K.mul (K.mul h (K.mul ν ν)) (K.add (K.mul (two' K) (Al K kz L (dF K (u T) (v T)))) (K.mul (two' K) (Al K kz L (dF K (w T) (v T)))))))
      K.zero
    = K.add (K.mul (two' K) (K.add (K.mul ν (Zl K kz L (dF K (u T) (v T)))) (K.mul (K.mul h (K.mul ν ν)) (Al K kz L (dF K (u T) (v T))))))
      (K.mul (two' K) (K.add (K.mul ν (Zl K kz L (dF K (w T) (v T)))) (K.mul (K.mul h (K.mul ν ν)) (Al K kz L (dF K (w T) (v T))))))
  lib_ring

theorem tri_eps (ν h eps : R) (hν : O.nn ν) (hh : O.nn h) (kz : I → Mode) (L : List I) (u v w : Nat → I → V3 R) (T : Nat)
    (h1 : Le K O.toCone (K.mul (pwr K ν T)
      (Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) T)) eps)
    (h2 : Le K O.toCone (K.mul (pwr K ν T)
      (Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) T)) eps) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz L (dF K (u t) (w t))) (fun t => Al K kz L (dF K (u t) (w t))) T))
      (K.mul (K.mul (two' K) (two' K)) eps) := by
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have t := le_mul_nn K O.toCone (pwr K ν T) _ _ (EnstGronwall.pwr_nn K O ν hν T) (tri_Q K O ν h hν hh kz L u v w T)
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (two' K) _ _ n2 h1) (le_mul_nn K O.toCone (two' K) _ _ n2 h2)
  refine le_trans' K O.toCone _ _ _ t (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s
    ⟨K.zero, O.nn_zero, ?_⟩))
  · generalize pwr K ν T = P
    generalize Q K ν h (fun t => Zl K kz L (dF K (u t) (v t))) (fun t => Al K kz L (dF K (u t) (v t))) T = X
    generalize Q K ν h (fun t => Zl K kz L (dF K (w t) (v t))) (fun t => Al K kz L (dF K (w t) (v t))) T = Y
    show K.add (K.mul P (K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) Y))) K.zero
      = K.add (K.mul (K.add K.one K.one) (K.mul P X)) (K.mul (K.add K.one K.one) (K.mul P Y))
    lib_ring
  · show K.add (K.add (K.mul (K.add K.one K.one) eps) (K.mul (K.add K.one K.one) eps)) K.zero
      = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) eps
    lib_ring

end Gen
end TruncTri

#print axioms TruncTri.tri3
#print axioms TruncTri.tri_W
#print axioms TruncTri.tri_Q
#print axioms TruncTri.tri_eps
