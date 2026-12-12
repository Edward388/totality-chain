/-
  ns/AgmonHalves.lean — T37 cycle 221 (goal G2, step 1): the shell weights of Agmon's two halves.

  Lean 4 core plus ns/Sobolev (cN_mul, cN_le, lsum_le_len), ns/BaselTail (tail), ns/Basel, lib/RingTac. Shell n
  (|k|_∞ = n + 1) has at most 26(n + 1)² modes; u_n = 1/(n + 1).
    low_weights    ω_i ≤ u_n² on shells n < K   ⇒  Σ_{n<K} Σ_{shell n} ω ≤ 26·K        (ω = |k|^{-2})
    high_weights   ω_i ≤ u_n⁴ on shells n > K   ⇒  Σ_{j<M} Σ_{shell K+1+j} ω ≤ 26·u_K   (ω = |k|^{-4})
  With Sobolev.sobolev: (Σ_low |û|)² ≤ 26K·Z and (Σ_high |û|)² ≤ 26 u_K·P — the hypotheses hL, hH of
  LocalContSobolev at cut K (low shells n < K, high shells n > K; shell K goes to either side with weight 26).
-/
import ns.Sobolev
import ns.BaselTail

namespace AgmonHalves
open DetChain NSChain LibRing Basel Sobolev

variable {R : Type} (K : CRing R) {I : Type}

theorem shell_bound (P : Cone K)
    (shell : Nat → List I) (ω : I → R) (n : Nat) (e : R) (he : P.nn e)
    (hlen : (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ i, List.Mem i (shell n) → Le K P (ω i) e) :
    Le K P (lsum K ω (shell n)) (K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) e)) := by
  refine le_trans' K P _ _ _ (lsum_le_len K P ω _ he (shell n) hw) ?_
  have c := cN_le K P _ _ hlen
  rw [cN_mul, cN_mul] at c
  have := Riccati.le_mul_left K P _ _ _ he c
  exact le_trans' K P _ _ _ ⟨K.zero, P.nn_zero, by lib_ring⟩ (le_trans' K P _ _ _ this ⟨K.zero, P.nn_zero, by lib_ring⟩)

theorem sumN_le (P : Cone K) (f g : Nat → R) (h : ∀ n, Le K P (f n) (g n)) : ∀ M, Le K P (sumN K f M) (sumN K g M)
  | 0 => le_refl' K P _
  | M + 1 => Riccati.le_add K P _ _ _ _ (sumN_le P f g h M) (h M)

/-- **Low shells.** -/
theorem low_weights (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (ω : I → R) (Kk : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (u n) (u n))) :
    Le K P (sumN K (fun n => lsum K ω (shell n)) Kk) (K.mul (cN K 26) (cN K Kk)) := by
  have s := sumN_le K P _ (fun _ => cN K 26)
    (fun n => by
      have b := shell_bound K P shell ω n _ (P.nn_sq _) (hlen n) (hw n)
      rw [show K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (cN K (n + 1))) (K.mul (u n) (u n)))
          = K.mul (cN K 26) (K.mul (K.mul (cN K (n + 1)) (u n)) (K.mul (cN K (n + 1)) (u n))) by lib_ring,
        hu n, show K.mul (cN K 26) (K.mul K.one K.one) = cN K 26 by lib_ring] at b
      exact b) Kk
  have c : ∀ M, sumN K (fun _ => cN K 26) M = K.mul (cN K 26) (cN K M) := by
    intro M; induction M with
    | zero => show K.zero = K.mul (cN K 26) K.zero; lib_ring
    | succ M ih => show K.add (sumN K (fun _ => cN K 26) M) (cN K 26) = K.mul (cN K 26) (K.add (cN K M) K.one); rw [ih]; lib_ring
  rw [c] at s; exact s

/-- **High shells.** -/
theorem high_weights (P : Cone K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (ω : I → R) (Kk M : Nat)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K P (ω i) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n)))) :
    Le K P (sumN K (fun j => lsum K ω (shell (Kk + j + 1))) M) (K.mul (cN K 26) (u Kk)) := by
  have s := sumN_le K P _ (fun j => K.mul (cN K 26) (K.mul (u (Kk + j + 1)) (u (Kk + j + 1))))
    (fun j => by
      have b := shell_bound K P shell ω (Kk + j + 1) _ (P.nn_mul _ _ (P.nn_sq _) (P.nn_sq _)) (hlen _) (hw _)
      have e : K.mul (cN K 26) (K.mul (K.mul (cN K (Kk + j + 1 + 1)) (cN K (Kk + j + 1 + 1)))
            (K.mul (K.mul (u (Kk + j + 1)) (u (Kk + j + 1))) (K.mul (u (Kk + j + 1)) (u (Kk + j + 1)))))
          = K.mul (cN K 26) (K.mul (K.mul (K.mul (cN K (Kk + j + 1 + 1)) (u (Kk + j + 1)))
              (K.mul (cN K (Kk + j + 1 + 1)) (u (Kk + j + 1)))) (K.mul (u (Kk + j + 1)) (u (Kk + j + 1)))) := by lib_ring
      rw [e, hu (Kk + j + 1), show K.mul (cN K 26) (K.mul (K.mul K.one K.one) (K.mul (u (Kk + j + 1)) (u (Kk + j + 1))))
          = K.mul (cN K 26) (K.mul (u (Kk + j + 1)) (u (Kk + j + 1))) by lib_ring] at b
      exact b) M
  rw [sumN_mul_left] at s
  have t := Riccati.le_mul_left K P _ _ _ (cN_nn K P (Basel.one_nn K P) 26) (BaselTail.tail K P u hu Kk M)
  exact le_trans' K P _ _ _ s t

end AgmonHalves

#print axioms AgmonHalves.shell_bound
#print axioms AgmonHalves.sumN_le
#print axioms AgmonHalves.low_weights
#print axioms AgmonHalves.high_weights
