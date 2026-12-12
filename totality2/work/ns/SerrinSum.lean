/-
  ns/SerrinSum.lean — T37 cycle 152: the discrete Prodi–Serrin continuation bound with a sum condition.

  Lean 4 core plus ns/SerrinDiscrete, lib/Gronwall, lib/RingTac. For a_k ≥ 0 and S_n = Σ_{k<n} a_k,
      Π_{k<n}(1 + a_k) · (1 − S_n) ≤ 1                         (no sign condition on 1 − S_n)
  and hence, if z_{k+1} ≤ (1 + a_k) z_k, z_0 ≥ 0 and S_N ≤ 1,
      z_N · (1 − S_N) ≤ z_0 .
  With a_k = h C ‖u_k‖²_∞ / ν: the enstrophy stays below z_0 / (1 − S) while h C Σ ‖u_k‖²_∞ / ν < 1.
-/
import ns.SerrinDiscrete

namespace SerrinSum
open DetChain LibRing LibCS LibGron SerrinDiscrete

variable {R : Type} (K : CRing R) (P : Pos K)

def sumA (a : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumA a n) (a n)

theorem sumA_nn (a : Nat → R) (ha : ∀ k, P.nn (a k)) : ∀ n, P.nn (sumA K a n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (sumA_nn a ha n) (ha n)

theorem prodC_nn (a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) : ∀ n, P.nn (prodC K a n)
  | 0 => hone
  | n + 1 => P.nn_mul _ _ (P.nn_add _ _ hone (ha n)) (prodC_nn a ha hone n)

theorem bern (a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) :
    ∀ n, le K P (K.mul (prodC K a n) (sub K K.one (sumA K a n))) K.one
  | 0 => by
      unfold le
      rw [show sub K K.one (K.mul (prodC K a 0) (sub K K.one (sumA K a 0))) = K.zero by
        show sub K K.one (K.mul K.one (sub K K.one K.zero)) = K.zero; lib_ring]
      exact P.nn_zero
  | n + 1 => by
      have ih := bern a ha hone n
      unfold le at ih ⊢
      have hX := prodC_nn K P a ha hone n
      have hS := sumA_nn K P a ha n
      rw [show sub K K.one (K.mul (prodC K a (n + 1)) (sub K K.one (sumA K a (n + 1))))
          = K.add (K.add (sub K K.one (K.mul (prodC K a n) (sub K K.one (sumA K a n))))
                         (K.mul (a n) (K.mul (prodC K a n) (sumA K a n))))
                  (K.mul (K.mul (a n) (a n)) (prodC K a n)) by
        show sub K K.one (K.mul (K.mul (K.add K.one (a n)) (prodC K a n)) (sub K K.one (K.add (sumA K a n) (a n))))
          = _
        lib_ring]
      exact P.nn_add _ _ (P.nn_add _ _ ih (P.nn_mul _ _ (ha n) (P.nn_mul _ _ hX hS)))
        (P.nn_mul _ _ (P.nn_sq _) hX)

theorem serrin_sum (z a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) (hz0 : P.nn (z 0))
    (step : ∀ k, le K P (z (k + 1)) (K.mul (K.add K.one (a k)) (z k)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K a N))) :
    le K P (K.mul (z N) (sub K K.one (sumA K a N))) (z 0) := by
  have s := serrin K P z a ha hone step N
  have m := le_mul_left K P hS s
  have b := le_mul_left K P hz0 (bern K P a ha hone N)
  have m' : le K P (K.mul (z N) (sub K K.one (sumA K a N)))
      (K.mul (z 0) (K.mul (prodC K a N) (sub K K.one (sumA K a N)))) := by
    rw [show K.mul (z N) (sub K K.one (sumA K a N)) = K.mul (sub K K.one (sumA K a N)) (z N) by lib_ring,
        show K.mul (z 0) (K.mul (prodC K a N) (sub K K.one (sumA K a N)))
          = K.mul (sub K K.one (sumA K a N)) (K.mul (prodC K a N) (z 0)) by lib_ring]
    exact m
  have t := le_trans K P m' b
  rw [show K.mul (z 0) K.one = z 0 by lib_ring] at t
  exact t

end SerrinSum

#print axioms SerrinSum.sumA_nn
#print axioms SerrinSum.prodC_nn
#print axioms SerrinSum.bern
#print axioms SerrinSum.serrin_sum
