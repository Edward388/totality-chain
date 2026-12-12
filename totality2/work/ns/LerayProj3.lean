/-
  ns/LerayProj3.lean — T37 cycle 892 (G592b piece): the Leray projection does not increase energy, mode by mode and
  summed, over any commutative ring with a nonnegative cone (ℚ included): for κ_p ≥ 0 with κ_p (k_p·k_p) = 1,
    |P_p v|² ≤ |v|²     and     Σ_{p<N} |P_p v_p|² ≤ Σ_{p<N} |v_p|².
  So a bound Σ_p |N_p|² ≤ C·E² for the Galerkin force passes to the projected force P N, as SemiGlobal needs.

  Lean 4 core plus ns/LerayProj (proj, energy), ns/DyadicLarge (sum_le).
-/
import ns.LerayProj
import ns.DyadicLarge

namespace LerayProj3
open DetChain NSChain FourierGalerkin LerayProj DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem proj_le (κ : R) (k v : V3 R) (hnn : P.nn κ) (hκ : K.mul (dot3 K k k) κ = K.one) :
    Le K P (dot3 K (proj K κ k v) (proj K κ k v)) (dot3 K v v) :=
  ⟨K.mul (K.mul (dot3 K k v) (dot3 K k v)) κ, P.nn_mul _ _ (P.nn_sq _) hnn, energy K κ k v hκ⟩

theorem proj_sum_le (κ : Nat → R) (k v : Nat → V3 R) (hnn : ∀ p, P.nn (κ p))
    (hκ : ∀ p, K.mul (dot3 K (k p) (k p)) (κ p) = K.one) (N : Nat) :
    Le K P (sumN K (fun p => dot3 K (proj K (κ p) (k p) (v p)) (proj K (κ p) (k p) (v p))) N)
      (sumN K (fun p => dot3 K (v p) (v p)) N) :=
  sum_le K P _ _ (fun p => proj_le K P (κ p) (k p) (v p) (hnn p) (hκ p)) N

end Gen

end LerayProj3

#print axioms LerayProj3.proj_le
#print axioms LerayProj3.proj_sum_le
