/-
  ns/WindowChain.lean — T37 (goal G795b, piece a): chaining window estimates, over an ordered ring. If on consecutive
  windows the truncation difference energy obeys d_{k+1} ≤ c·d_k + s (c, s ≥ 0; LargeCauchy on window k, with the
  restart at the window start), then
    window_chain   d_K ≤ c^K·d_0 + s·Σ_{j<K} c^j.
  With c and s from LargeCauchy/GronwallH (c ≈ 2^k, s → 0 as the cutoff grows) the Cauchy property passes from one
  window to K windows — as long as each window's local-time hypotheses hold (bounded Q at the window starts).

  Lean 4 core plus ns/EnstGronwall (pwr), NSChain (sumN).
-/
import ns.EnstGronwall

namespace WindowChain
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- c·Σ_{j<k} c^j + 1 = Σ_{j<k+1} c^j -/
theorem geom_shift (c : R) : ∀ k : Nat,
    K.add (K.mul c (sumN K (pwr K c) k)) K.one = sumN K (pwr K c) (k + 1)
  | 0 => by show K.add (K.mul c K.zero) K.one = K.add K.zero K.one; lib_ring
  | k + 1 => by
    have ih := geom_shift c k
    show K.add (K.mul c (K.add (sumN K (pwr K c) k) (pwr K c k))) K.one
      = K.add (sumN K (pwr K c) (k + 1)) (K.mul c (pwr K c k))
    rw [← ih]; lib_ring

/-- **d_K ≤ c^K d_0 + s Σ_{j<K} c^j** -/
theorem window_chain (c s : R) (d : Nat → R) (hc : O.nn c)
    (hstep : ∀ k, Le K O.toCone (d (k + 1)) (K.add (K.mul c (d k)) s)) :
    ∀ K' : Nat, Le K O.toCone (d K') (K.add (K.mul (pwr K c K') (d 0)) (K.mul s (sumN K (pwr K c) K'))) := by
  intro K'
  induction K' with
  | zero => exact ⟨K.zero, O.nn_zero, by show K.add (d 0) K.zero = K.add (K.mul K.one (d 0)) (K.mul s K.zero); lib_ring⟩
  | succ k ih =>
    have m := le_mul_nn K O.toCone c _ _ hc ih
    have t := le_trans' K O.toCone _ _ _ (hstep k) (le_add' K O.toCone _ _ _ _ m (le_refl' K O.toCone s))
    refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul c (K.add (K.mul (pwr K c k) (d 0)) (K.mul s (sumN K (pwr K c) k)))) s) K.zero
      = K.add (K.mul (K.mul c (pwr K c k)) (d 0)) (K.mul s (sumN K (pwr K c) (k + 1)))
    rw [← geom_shift K c k]; lib_ring

end Gen

end WindowChain

#print axioms WindowChain.geom_shift
#print axioms WindowChain.window_chain
