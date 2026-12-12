/-
  ns/DyadicLargeCN.lean — T37 cycle 686 (goal G399): the large-data bound of ns/DyadicLarge for actual
  Crank–Nicolson time steps.

  Lean 4 core plus ns/DyadicCN, ns/DyadicLarge. With s_t = a_{t+1} + a_t and, for every step, the hypotheses
  of DyadicLarge.rate_bound on s_t (shells ≤ A, s² ≤ E, tail shells n ≥ n₀ below the critical threshold M_n),
    cn_large_step    E_w(a_{t+1}) ≤ E_w(a_t) + h·B,        B = Σ_{n<N} [n < n₀] q_n E A
    cn_large_global  E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·B    (linear growth in t)
  and B does not depend on N ≥ n₀ (DyadicLarge.head_stable): no truncation of the supercritical model
  blows up, uniformly in N.
-/
import ns.DyadicCN
import ns.DyadicLarge

namespace DyadicLargeCN
open DetChain NSChain DyadicHs DyadicCN DyadicLarge

section Ring
variable {R : Type} (K : CRing R)

def headB (w c : Nat → R) (E A : R) (n0 N : Nat) : R :=
  sumN K (fun n => if n < n0 then K.mul (qq K w c n) (K.mul E A) else K.zero) N

theorem cn_large_step (P : Cone K) (w c k a a' M : Nat → R) (h nu A E : R) (n0 N : Nat) (hh : P.nn h)
    (h0 : a 0 = K.zero) (h0' : a' 0 = K.zero) (hN : a (N + 1) = K.zero) (hN' : a' (N + 1) = K.zero)
    (step : ∀ n, K.add (a' (n + 1)) (K.neg (a (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a' (n + 1)) (a (n + 1))))))
          (dyN K c (fun i => K.add (a' i) (a i)) n)))
    (hq : ∀ n, P.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (htail : ∀ n, n0 ≤ n → Le K P (K.add (a' (n + 1)) (a (n + 1))) (M n))
    (hA : ∀ n, Le K P (K.add (a' (n + 1)) (a (n + 1))) A) (hAnn : P.nn A)
    (hE : ∀ n, Le K P (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))) E)
    (hD : ∀ n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n)
      (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))))) :
    Le K P (Ew K w a' N) (K.add (Ew K w a N) (K.mul h (headB K w c E A n0 N))) := by
  have s0 : K.add (a' 0) (a 0) = K.zero := by rw [h0, h0', K.zero_add]
  have sN : K.add (a' (N + 1)) (a (N + 1)) = K.zero := by rw [hN, hN', K.zero_add]
  have hr := rate_bound K P w c k (fun i => K.add (a' i) (a i)) M nu A E n0 N s0 sN hq hcrit htail hA hAnn hE hD
  rw [cn_hs_identity K w c k a a' (fun i => K.add (a' i) (a i)) h nu N (fun _ => rfl) step]
  exact le_add' K P _ _ _ _ (le_refl' K P _) (le_mul_nn K P h _ _ hh hr)

theorem cn_large_global (P : Cone K) (w c k M : Nat → R) (a : Nat → Nat → R) (h nu A E : R) (n0 N : Nat)
    (hh : P.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hN : ∀ t, a t (N + 1) = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hq : ∀ n, P.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (htail : ∀ t n, n0 ≤ n → Le K P (K.add (a (t + 1) (n + 1)) (a t (n + 1))) (M n))
    (hA : ∀ t n, Le K P (K.add (a (t + 1) (n + 1)) (a t (n + 1))) A) (hAnn : P.nn A)
    (hE : ∀ t n, Le K P (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n))) E)
    (hD : ∀ t n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n)
      (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n))))))) :
    ∀ t, Le K P (Ew K w (a t) N)
      (K.add (Ew K w (a 0) N) (sumN K (fun _ => K.mul h (headB K w c E A n0 N)) t))
  | 0 => ⟨K.zero, P.nn_zero, by show K.add _ _ = K.add _ K.zero; rw [add_zero']⟩
  | t + 1 => by
      have s1 := cn_large_step K P w c k (a t) (a (t + 1)) M h nu A E n0 N hh (h0 t) (h0 (t + 1)) (hN t)
        (hN (t + 1)) (step t) hq hcrit (htail t) (hA t) hAnn (hE t) (hD t)
      have ih := cn_large_global P w c k M a h nu A E n0 N hh h0 hN step hq hcrit htail hA hAnn hE hD t
      have s2 := le_add' K P _ _ _ _ ih (le_refl' K P (K.mul h (headB K w c E A n0 N)))
      have s3 := le_trans' K P _ _ _ s1 s2
      show Le K P _ (K.add (Ew K w (a 0) N)
        (K.add (sumN K (fun _ => K.mul h (headB K w c E A n0 N)) t) (K.mul h (headB K w c E A n0 N))))
      rw [← K.add_assoc]
      exact s3

end Ring

end DyadicLargeCN

#print axioms DyadicLargeCN.cn_large_step
#print axioms DyadicLargeCN.cn_large_global
