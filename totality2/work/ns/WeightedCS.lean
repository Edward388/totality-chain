/-
  ns/WeightedCS.lean — T37 cycle 59: the weighted form of the transfer bound.

  Lean 4 core plus ns/TriadSum (lsum_le, lsum_nn) and ns/SumCS. Split each triad term as T_t = x_t·y_t
  with x_t² ≤ α_t and y_t² ≤ ω_t. Then
      (Σ_t T_t)² ≤ (Σ_t α_t)(Σ_t ω_t).
  With y_t = |k_t|^{-s}·(…) the weight sum Σω is a lattice sum Σ_k |k|^{-2s}, finite for s > 3/2 in 3D
  and independent of the truncation: this replaces the factor |l| of TriadSum (the Sobolev-type route
  to a truncation-uniform local time for H^s data, s > 3/2; with Riccati).
    le_mul_both'   0 ≤ a ≤ b, 0 ≤ c ≤ d ⇒ ac ≤ bd
    weighted_cs    the bound above
-/
import ns.TriadSum

namespace WeightedCS
open DetChain NSChain SumCS TriadSum

variable {R : Type} (K : CRing R) {I : Type}

theorem le_mul_both' (P : Cone K) (a b c d : R) (ha : P.nn a) (hd : P.nn d)
    (h1 : Le K P a b) (h2 : Le K P c d) : Le K P (K.mul a c) (K.mul b d) :=
  TriadBound.le_mul_both K P a b c d ha hd h1 h2

theorem weighted_cs (P : Cone K) (x y α ω : I → R) (l : List I)
    (hx : ∀ t, Le K P (sq K (x t)) (α t)) (hy : ∀ t, Le K P (sq K (y t)) (ω t))
    (hω : ∀ t, P.nn (ω t)) :
    Le K P (sq K (lsum K (fun t => K.mul (x t) (y t)) l))
      (K.mul (lsum K α l) (lsum K ω l)) :=
  le_trans' K P _ _ _ (cs_sum K P x y l)
    (le_mul_both' K P _ _ _ _ (lsum_nn K P _ (fun t => P.nn_sq (x t)) l) (lsum_nn K P _ hω l)
      (lsum_le K P _ _ hx l) (lsum_le K P _ _ hy l))

end WeightedCS

#print axioms WeightedCS.le_mul_both'
#print axioms WeightedCS.weighted_cs
