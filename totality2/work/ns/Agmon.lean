/-
  ns/Agmon.lean — T37 cycle 137: Agmon's inequality for 3D truncations, with K free:
      (Σ_low |û| + Σ_high |û|)² ≤ 2·W_low·Σ|k|²|û|² + 2·W_high·Σ|k|⁴|û|²,
      W_low = Σ_{shells n<K} 26(n+1)²·u_n² = 26K,   W_high ≤ 26·u_K   (u_n = 1/(n+1))
  so (Σ|û|)² ≤ 52K‖∇u‖² + 52‖Δu‖²/(K+1) for every K — choosing K ≈ ‖Δu‖/‖∇u‖ gives ‖u‖_∞² ≤ C‖∇u‖‖Δu‖.

  Lean 4 core plus ns/Sobolev (sobolev, cN, lsum_le_len), ns/BaselTail, ns/Basel, lib/RingTac.
    sq_add_le    (a + b)² ≤ 2a² + 2b²
    low_weight   Σ_{n<K} 26(n+1)² u_n² = 26·K           (each shell term is 26)
    agmon        the combination, from two Sobolev-type bounds
-/
import ns.Sobolev
import ns.BaselTail

namespace Agmon
open DetChain NSChain LibRing Basel SumCS

variable {R : Type} (K : CRing R) {I : Type}

theorem sq_add_le (P : Cone K) (a b : R) :
    Le K P (sq K (K.add a b)) (K.add (K.add (sq K a) (sq K a)) (K.add (sq K b) (sq K b))) :=
  ⟨sq K (sub K a b), P.nn_sq _, by unfold sq; lib_ring⟩

theorem low_weight (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one) :
    ∀ Kk, sumN K (fun n => K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.mul (u n) (u n)))) Kk
      = K.mul (cN K 26) (cN K Kk)
  | 0 => by show K.zero = K.mul (cN K 26) K.zero; lib_ring
  | Kk + 1 => by
    show K.add (sumN K _ Kk) (K.mul (cN K 26) (K.mul (K.mul (cN K (Kk + 1)) (cN K (Kk + 1))) (K.mul (u Kk) (u Kk))))
      = K.mul (cN K 26) (K.add (cN K Kk) K.one)
    rw [low_weight u hu Kk]
    have h := hu Kk
    revert h
    generalize cN K (Kk + 1) = c
    generalize u Kk = a
    intro h
    rw [show K.mul (K.mul c c) (K.mul a a) = K.mul (K.mul c a) (K.mul c a) by lib_ring, h]; lib_ring

/-- **Agmon, combination step**: from Sobolev-type bounds on the low and the high part. -/
theorem agmon (P : Cone K) (XL XH WL WH ZL PH : R)
    (hL : Le K P (sq K XL) (K.mul WL ZL)) (hH : Le K P (sq K XH) (K.mul WH PH)) :
    Le K P (sq K (K.add XL XH))
      (K.add (K.add (K.mul WL ZL) (K.mul WL ZL)) (K.add (K.mul WH PH) (K.mul WH PH))) :=
  le_trans' K P _ _ _ (sq_add_le K P XL XH)
    (Riccati.le_add K P _ _ _ _ (Riccati.le_add K P _ _ _ _ hL hL) (Riccati.le_add K P _ _ _ _ hH hH))

end Agmon

#print axioms Agmon.sq_add_le
#print axioms Agmon.low_weight
#print axioms Agmon.agmon
