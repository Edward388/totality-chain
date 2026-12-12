/-
  ns/SerrinForced.lean — T37 cycle 173: the discrete Prodi–Serrin bound with a force.

  Lean 4 core plus ns/SerrinSum (sumA, prodC_nn), ns/SerrinDiscrete (prodC), lib/Gronwall, lib/RingTac.
    prod_ge_one   a_k ≥ 0  ⇒  Π_{k<n}(1 + a_k) ≥ 1
    serrin_forced z_{k+1} ≤ (1 + a_k) z_k + b_k, a_k, b_k ≥ 0  ⇒  z_N ≤ Π_{k<N}(1 + a_k) · (z_0 + Σ_{k<N} b_k)
  With a_k = hc²‖u_k‖²_∞/(2ν) and b_k = (h/ν)‖f_k‖² (ForcedEnstrophy): the forced enstrophy stays bounded
  while Σ‖u_k‖²_∞ and Σ‖f_k‖² are finite.
-/
import ns.SerrinSum

namespace SerrinForced
open DetChain LibRing LibCS LibGron SerrinDiscrete SerrinSum

variable {R : Type} (K : CRing R) (P : Pos K)

theorem prod_ge_one (a : Nat → R) (ha : ∀ k, P.nn (a k)) (hone : P.nn K.one) :
    ∀ n, le K P K.one (prodC K a n)
  | 0 => le_refl K P _
  | n + 1 => by
      have ih := prod_ge_one a ha hone n
      unfold le at ih ⊢
      rw [show sub K (prodC K a (n + 1)) K.one
          = K.add (K.mul (K.add K.one (a n)) (sub K (prodC K a n) K.one)) (a n) by
        show sub K (K.mul (K.add K.one (a n)) (prodC K a n)) K.one = _; lib_ring]
      exact P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ hone (ha n)) ih) (ha n)

/-- **Forced discrete Serrin bound.** -/
theorem serrin_forced (z a b : Nat → R) (ha : ∀ k, P.nn (a k)) (hb : ∀ k, P.nn (b k)) (hone : P.nn K.one)
    (step : ∀ k, le K P (z (k + 1)) (K.add (K.mul (K.add K.one (a k)) (z k)) (b k))) :
    ∀ N, le K P (z N) (K.mul (prodC K a N) (K.add (z 0) (sumA K b N)))
  | 0 => by
      show le K P (z 0) (K.mul K.one (K.add (z 0) K.zero))
      unfold le; rw [show sub K (K.mul K.one (K.add (z 0) K.zero)) (z 0) = K.zero by lib_ring]; exact P.nn_zero
  | N + 1 => by
      have ih := serrin_forced z a b ha hb hone step N
      have g := prod_ge_one K P a ha hone (N + 1)
      have s := step N
      unfold le at ih g s ⊢
      -- target − z_{N+1} = [(1+a)Πz-part − z_{N+1}] + (1+a)(Π(z0+B) − z_N) + (Π_{N+1} − 1) b_N
      rw [show sub K (K.mul (prodC K a (N + 1)) (K.add (z 0) (sumA K b (N + 1)))) (z (N + 1))
          = K.add (K.add (sub K (K.add (K.mul (K.add K.one (a N)) (z N)) (b N)) (z (N + 1)))
              (K.mul (K.add K.one (a N)) (sub K (K.mul (prodC K a N) (K.add (z 0) (sumA K b N))) (z N))))
              (K.mul (sub K (K.mul (K.add K.one (a N)) (prodC K a N)) K.one) (b N)) by
        show sub K (K.mul (K.mul (K.add K.one (a N)) (prodC K a N)) (K.add (z 0) (K.add (sumA K b N) (b N)))) (z (N + 1)) = _
        lib_ring]
      exact P.nn_add _ _ (P.nn_add _ _ s (P.nn_mul _ _ (P.nn_add _ _ hone (ha N)) ih)) (P.nn_mul _ _ g (hb N))

end SerrinForced

#print axioms SerrinForced.prod_ge_one
#print axioms SerrinForced.serrin_forced
