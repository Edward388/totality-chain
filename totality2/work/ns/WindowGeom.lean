/-
  ns/WindowGeom.lean — T37 (goal G795b, piece f): the geometric sum of the window chain in closed form, over an
  ordered ring. For c ≥ 2:
    geom_le       Σ_{j<K} c^j ≤ c^K,
    chain_closed  c^K d₀ + c s₀ Σ_{j<K} c^j ≤ c^K (d₀ + c s₀)   (s₀ ≥ 0),
    two_pow_ge    2^(k+1) ≥ 2,
  so the large-data window chain (WindowLarge.large_explicit, factor 2^(k+1)) gives d_K ≤ 2^((k+1)K) (d₀ + 2^(k+1) S₀).

  Lean 4 core plus ns/WindowBound.
-/
import ns.WindowBound

namespace WindowGeom
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **Σ_{j<K} c^j ≤ c^K for c ≥ 2** -/
theorem geom_le (c : R) (hc : O.nn c) (hc2 : Le K O.toCone (K.add K.one K.one) c) :
    ∀ n : Nat, Le K O.toCone (sumN K (pwr K c) n) (pwr K c n)
  | 0 => ⟨K.one, RatModel.nn_one' K O.toCone, by show K.add K.zero K.one = K.one; lib_ring⟩
  | n + 1 => by
    have s := le_add' K O.toCone _ _ _ _ (geom_le c hc hc2 n) (le_refl' K O.toCone (pwr K c n))
    have m := ForceSob.le_mul_right' K O.toCone hc2 (pwr_nn K O c hc n)
    refine le_trans' K O.toCone _ _ _ s ?_
    have e : K.add (pwr K c n) (pwr K c n) = K.mul (K.add K.one K.one) (pwr K c n) := by lib_ring
    rw [e]; exact m

/-- **c^K d₀ + c s₀ Σ_{j<K} c^j ≤ c^K (d₀ + c s₀)** -/
theorem chain_closed (c d0 s0 : R) (hc : O.nn c) (hc2 : Le K O.toCone (K.add K.one K.one) c) (hs0 : O.nn s0)
    (n : Nat) :
    Le K O.toCone (K.add (K.mul (pwr K c n) d0) (K.mul (K.mul c s0) (sumN K (pwr K c) n)))
      (K.mul (pwr K c n) (K.add d0 (K.mul c s0))) := by
  have t := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul (pwr K c n) d0))
    (le_mul_nn K O.toCone (K.mul c s0) _ _ (O.nn_mul _ _ hc hs0) (geom_le K O c hc hc2 n))
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  lib_ring

theorem one_le_two_pow : ∀ k : Nat, Le K O.toCone K.one (pwr K (K.add K.one K.one) k)
  | 0 => le_refl' K O.toCone _
  | k + 1 => by
    have ih := one_le_two_pow k
    have n1 : O.nn (pwr K (K.add K.one K.one) k) :=
      pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) k
    refine le_trans' K O.toCone _ _ _ ih ⟨pwr K (K.add K.one K.one) k, n1, ?_⟩
    show K.add (pwr K (K.add K.one K.one) k) (pwr K (K.add K.one K.one) k)
      = K.mul (K.add K.one K.one) (pwr K (K.add K.one K.one) k)
    lib_ring

/-- 2^(k+1) ≥ 2 -/
theorem two_pow_ge (k : Nat) : Le K O.toCone (K.add K.one K.one) (pwr K (K.add K.one K.one) (k + 1)) := by
  have m := le_mul_nn K O.toCone (K.add K.one K.one) _ _
    (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (one_le_two_pow K O k)
  have e : K.mul (K.add K.one K.one) K.one = K.add K.one K.one := by lib_ring
  rw [e] at m; exact m

end Gen

end WindowGeom

#print axioms WindowGeom.geom_le
#print axioms WindowGeom.chain_closed
#print axioms WindowGeom.one_le_two_pow
#print axioms WindowGeom.two_pow_ge
