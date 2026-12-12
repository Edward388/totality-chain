/-
  ns/SerrinMid.lean — T37 cycle 215 (goal G1, step 4): the discrete Prodi–Serrin bound for Crank–Nicolson runs.

  Lean 4 core plus ns/SerrinSum (sumA, prodC, bern), lib/Gronwall, lib/RingTac. With 0 ≤ b_k ≤ 1 and
      z_{k+1} (1 − b_k) ≤ (1 + b_k) z_k        (MidpointStep with b = hc²X²/(2ν), after dividing by 2·2ν)
    prodM          Π_{k<n} (1 − b_k)
    weier          Π (1 − b_k) ≥ 1 − Σ b_k                    (Weierstrass product inequality)
    mid_prod       z_N Π (1 − b_k) ≤ z_0 Π (1 + b_k)
    serrin_mid     z_N (1 − S_N)² ≤ z_0       (S_N = Σ_{k<N} b_k ≤ 1)
  The CN enstrophy stays below z_0/(1 − S)² while (hc²/2ν) Σ ‖u_k‖²_∞ < 1 — the square is the price of the midpoint.
-/
import ns.SerrinSum

namespace SerrinMid
open DetChain LibRing LibCS LibGron SerrinDiscrete SerrinSum

variable {R : Type} (K : CRing R) (P : Pos K)

def prodM (b : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (sub K K.one (b n)) (prodM b n)

theorem prodM_nn (b : Nat → R) (hb1 : ∀ k, P.nn (sub K K.one (b k))) (hone : P.nn K.one) :
    ∀ n, P.nn (prodM K b n)
  | 0 => hone
  | n + 1 => P.nn_mul _ _ (hb1 n) (prodM_nn b hb1 hone n)

/-- **Weierstrass.** -/
theorem weier (b : Nat → R) (hb : ∀ k, P.nn (b k)) (hb1 : ∀ k, P.nn (sub K K.one (b k))) :
    ∀ n, le K P (sub K K.one (sumA K b n)) (prodM K b n)
  | 0 => by
    unfold le; show P.nn (sub K K.one (sub K K.one K.zero))
    rw [show sub K K.one (sub K K.one K.zero) = K.zero by lib_ring]; exact P.nn_zero
  | n + 1 => by
    have ih := weier b hb hb1 n
    unfold le at ih ⊢
    show P.nn (sub K (K.mul (sub K K.one (b n)) (prodM K b n)) (sub K K.one (K.add (sumA K b n) (b n))))
    rw [show sub K (K.mul (sub K K.one (b n)) (prodM K b n)) (sub K K.one (K.add (sumA K b n) (b n)))
        = K.add (K.mul (sub K K.one (b n)) (sub K (prodM K b n) (sub K K.one (sumA K b n))))
            (K.mul (b n) (sumA K b n)) by lib_ring]
    exact P.nn_add _ _ (P.nn_mul _ _ (hb1 n) ih) (P.nn_mul _ _ (hb n) (sumA_nn K P b hb n))

theorem mid_prod (z b : Nat → R) (hb : ∀ k, P.nn (b k)) (hb1 : ∀ k, P.nn (sub K K.one (b k)))
    (hone : P.nn K.one)
    (step : ∀ k, le K P (K.mul (z (k + 1)) (sub K K.one (b k))) (K.mul (K.add K.one (b k)) (z k))) :
    ∀ N, le K P (K.mul (z N) (prodM K b N)) (K.mul (z 0) (prodC K b N))
  | 0 => by
    unfold le; show P.nn (sub K (K.mul (z 0) K.one) (K.mul (z 0) K.one))
    rw [show sub K (K.mul (z 0) K.one) (K.mul (z 0) K.one) = K.zero by lib_ring]; exact P.nn_zero
  | N + 1 => by
    have ih := mid_prod z b hb hb1 hone step N
    have s := le_mul_left K P (prodM_nn K P b hb1 hone N) (step N)
    have t := le_mul_left K P (P.nn_add _ _ hone (hb N)) ih
    unfold le at s t ⊢
    show P.nn (sub K (K.mul (z 0) (K.mul (K.add K.one (b N)) (prodC K b N)))
      (K.mul (z (N + 1)) (K.mul (sub K K.one (b N)) (prodM K b N))))
    rw [show sub K (K.mul (z 0) (K.mul (K.add K.one (b N)) (prodC K b N)))
          (K.mul (z (N + 1)) (K.mul (sub K K.one (b N)) (prodM K b N)))
        = K.add (sub K (K.mul (K.add K.one (b N)) (K.mul (z 0) (prodC K b N)))
              (K.mul (K.add K.one (b N)) (K.mul (z N) (prodM K b N))))
            (sub K (K.mul (prodM K b N) (K.mul (K.add K.one (b N)) (z N)))
              (K.mul (prodM K b N) (K.mul (z (N + 1)) (sub K K.one (b N))))) by lib_ring]
    exact P.nn_add _ _ t s

/-- **Discrete Prodi–Serrin, Crank–Nicolson form.** -/
theorem serrin_mid (z b : Nat → R) (hb : ∀ k, P.nn (b k)) (hb1 : ∀ k, P.nn (sub K K.one (b k)))
    (hone : P.nn K.one) (hz : ∀ k, P.nn (z k))
    (step : ∀ k, le K P (K.mul (z (k + 1)) (sub K K.one (b k))) (K.mul (K.add K.one (b k)) (z k)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K b N))) :
    le K P (K.mul (z N) (K.mul (sub K K.one (sumA K b N)) (sub K K.one (sumA K b N)))) (z 0) := by
  -- z_N (1−S)(1−S) ≤ z_N Π(1−b) (1−S) ≤ z_0 Π(1+b) (1−S) ≤ z_0
  have w := le_mul_left K P (P.nn_mul _ _ (hz N) hS) (weier K P b hb hb1 N)
  have m := le_mul_left K P hS (mid_prod K P z b hb hb1 hone step N)
  have br := le_mul_left K P (hz 0) (bern K P b hb hone N)
  unfold le at w m br ⊢
  rw [show sub K (z 0) (K.mul (z N) (K.mul (sub K K.one (sumA K b N)) (sub K K.one (sumA K b N))))
      = K.add (K.add (sub K (K.mul (K.mul (z N) (sub K K.one (sumA K b N))) (prodM K b N))
              (K.mul (K.mul (z N) (sub K K.one (sumA K b N))) (sub K K.one (sumA K b N))))
            (sub K (K.mul (sub K K.one (sumA K b N)) (K.mul (z 0) (prodC K b N)))
              (K.mul (sub K K.one (sumA K b N)) (K.mul (z N) (prodM K b N)))))
          (sub K (K.mul (z 0) K.one) (K.mul (z 0) (K.mul (prodC K b N) (sub K K.one (sumA K b N))))) by lib_ring]
  exact P.nn_add _ _ (P.nn_add _ _ w m) br

end SerrinMid

#print axioms SerrinMid.prodM_nn
#print axioms SerrinMid.weier
#print axioms SerrinMid.mid_prod
#print axioms SerrinMid.serrin_mid
