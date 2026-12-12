/-
  ns/Riccati.lean — T37 cycle 48: the discrete Riccati comparison (local existence time).

  Lean 4 core plus NSChain (CRing, Cone, Le) and lib/RingTac. A nonnegative sequence with
      z_{k+1} ≤ z_k + δ z_k²      (the explicit-Euler form of Z' ≤ C Z², δ = hC)
  and z_0 ≤ B stays below 2B for N steps whenever N·δ·(2B)² ≤ B: the discrete local existence time
  N h ≈ 1/(4 C Z_0), which depends only on the initial size, not on the truncation. With the triad bound
  (TriadBound) summed into Z' ≤ C Z² (R1-gap: the C uniform in N), this is the local regularity step.
    le_add, le_mul_left, le_sq, rep_mono     cone arithmetic
    riccati_inv    z_k ≤ B + k·δ(2B)²  for k ≤ N
    riccati        z_k ≤ 2B           for k ≤ N
-/
import NSChain
import lib.RingTac

namespace Riccati
open DetChain NSChain

variable {R : Type} (K : CRing R)

def rep (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (rep x n) x

theorem le_add (P : Cone K) (x y u v : R) (h1 : Le K P x y) (h2 : Le K P u v) :
    Le K P (K.add x u) (K.add y v) := by
  cases h1 with
  | intro d1 h1 => cases h2 with
    | intro d2 h2 =>
      refine ⟨K.add d1 d2, P.nn_add _ _ h1.1 h2.1, ?_⟩
      rw [← h1.2, ← h2.2]; lib_ring

theorem le_mul_left (P : Cone K) (c x y : R) (hc : P.nn c) (h : Le K P x y) :
    Le K P (K.mul c x) (K.mul c y) := by
  cases h with
  | intro d h =>
    refine ⟨K.mul c d, P.nn_mul _ _ hc h.1, ?_⟩
    rw [← h.2]; lib_ring

theorem le_sq (P : Cone K) (x y : R) (hx : P.nn x) (h : Le K P x y) :
    Le K P (K.mul x x) (K.mul y y) := by
  cases h with
  | intro d h =>
    refine ⟨K.add (K.mul (K.add x x) d) (K.mul d d),
      P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ hx hx) h.1) (P.nn_sq d), ?_⟩
    rw [← h.2]; lib_ring

theorem rep_nn (P : Cone K) (q : R) (hq : P.nn q) : ∀ n, P.nn (rep K q n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (rep_nn P q hq n) hq

theorem rep_mono (P : Cone K) (q : R) (hq : P.nn q) (k : Nat) : ∀ j, Le K P (rep K q k) (rep K q (k + j))
  | 0 => le_refl' K P _
  | j + 1 => le_trans' K P _ _ _ (rep_mono P q hq k j) ⟨q, hq, rfl⟩

theorem le_ex {k N : Nat} (h : k ≤ N) : ∃ j, N = k + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => cases ih with
    | intro j hj => exact ⟨j + 1, by rw [hj]; rfl⟩

theorem riccati_inv (P : Cone K) (z : Nat → R) (B δ : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hδ : P.nn δ)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (z k) (K.mul δ (K.mul (z k) (z k)))))
    (h0 : Le K P (z 0) B)
    (hN : Le K P (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) N) B) :
    ∀ k, k ≤ N → Le K P (z k) (K.add B (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) k))
  | 0, _ => by
    show Le K P (z 0) (K.add B K.zero)
    rw [add_zero']; exact h0
  | k + 1, hk => by
    have q_nn : P.nn (K.mul δ (K.mul (K.add B B) (K.add B B))) := P.nn_mul _ _ hδ (P.nn_sq _)
    have ih := riccati_inv P z B δ N hz hδ step h0 hN k (Nat.le_of_succ_le hk)
    -- z_k ≤ 2B
    cases le_ex (Nat.le_of_succ_le hk) with
    | intro j hj =>
    have r : Le K P (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) k) B := by
      have m := rep_mono K P _ q_nn k j
      rw [← hj] at m
      exact le_trans' K P _ _ _ m hN
    have z2 : Le K P (z k) (K.add B B) := le_trans' K P _ _ _ ih (le_add K P _ _ _ _ (le_refl' K P B) r)
    have sq := le_mul_left K P δ _ _ hδ (le_sq K P _ _ (hz k) z2)
    refine le_trans' K P _ _ _ (step k) ?_
    have e : K.add B (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) (k + 1))
        = K.add (K.add B (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) k))
            (K.mul δ (K.mul (K.add B B) (K.add B B))) := by
      show K.add B (K.add _ _) = _; rw [K.add_assoc]
    rw [e]
    exact le_add K P _ _ _ _ ih sq

/-- **Discrete local existence**: z_k ≤ 2B for every k ≤ N. -/
theorem riccati (P : Cone K) (z : Nat → R) (B δ : R) (N : Nat)
    (hz : ∀ k, P.nn (z k)) (hδ : P.nn δ)
    (step : ∀ k, Le K P (z (k + 1)) (K.add (z k) (K.mul δ (K.mul (z k) (z k)))))
    (h0 : Le K P (z 0) B)
    (hN : Le K P (rep K (K.mul δ (K.mul (K.add B B) (K.add B B))) N) B)
    (k : Nat) (hk : k ≤ N) : Le K P (z k) (K.add B B) := by
  have q_nn : P.nn (K.mul δ (K.mul (K.add B B) (K.add B B))) := P.nn_mul _ _ hδ (P.nn_sq _)
  cases le_ex hk with
  | intro j hj =>
  have m := rep_mono K P _ q_nn k j
  rw [← hj] at m
  exact le_trans' K P _ _ _ (riccati_inv K P z B δ N hz hδ step h0 hN k hk)
    (le_add K P _ _ _ _ (le_refl' K P B) (le_trans' K P _ _ _ m hN))

end Riccati

#print axioms Riccati.le_add
#print axioms Riccati.le_mul_left
#print axioms Riccati.le_sq
#print axioms Riccati.rep_nn
#print axioms Riccati.rep_mono
#print axioms Riccati.le_ex
#print axioms Riccati.riccati_inv
#print axioms Riccati.riccati
