/-
  ns/DyadicCN.lean — T37 cycle 20: the small-data H^s bound of ns/DyadicHs for actual time steps.

  Lean 4 core plus ns/DyadicHs. Crank–Nicolson for the viscous dyadic model on shells 1..N:
      a'_{n+1} − a_{n+1} = h (−ν k_{n+1} s_{n+1} + N_n(s)),   s = a' + a,
  (the midpoint factors absorbed into h and the coefficients). Then
      E_w(a') = E_w(a) + h · Rate(s),   E_w(a) = Σ_{n<N} w_{n+1} a_{n+1}²,
  where Rate is the H^s rate of DyadicHs.hs_rate evaluated at s. With the small-data condition on s
  (every shell of s ≤ M, (w_{n+1} − w_n)c_n M = ν w_n k_n), Rate(s) ≤ 0 (DyadicHs.small_data), so:
    cn_hs_identity   E_w(a') = E_w(a) + h·Rate(s), every N, every ring
    cn_hs_step       E_w(a') ≤ E_w(a) for h ≥ 0
    cn_hs_global     if every step satisfies the small-data condition, E_w(a_t) ≤ E_w(a_0) for all t
                     (λ = 2, s = 1, α = 1/2: the H¹ energy of every truncation stays below its
                     initial value as long as the shells of a_t + a_{t+1} stay below ν/3)
-/
import ns.DyadicHs

namespace DyadicCN
open DetChain NSChain DyadicHs

section Ring
variable {R : Type} (K : CRing R)

def rate (w c k s : Nat → R) (nu : R) (N : Nat) : R :=
  sumN K (fun n => K.mul (w (n + 1)) (K.mul (s (n + 1))
    (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (s (n + 1))))) (dyN K c s n)))) N

def Ew (w a : Nat → R) (N : Nat) : R := sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1)) (a (n + 1)))) N

theorem cn_hs_identity (w c k a a' s : Nat → R) (h nu : R) (N : Nat)
    (hs : ∀ i, s i = K.add (a' i) (a i))
    (step : ∀ n, K.add (a' (n + 1)) (K.neg (a (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (s (n + 1))))) (dyN K c s n))) :
    Ew K w a' N = K.add (Ew K w a N) (K.mul h (rate K w c k s nu N)) := by
  unfold Ew rate
  rw [← sumN_mul_left, ← sumN_add]
  apply sumN_ext
  intro n
  rw [sq_diff K (a' (n + 1)) (a (n + 1)), step n, K.distrib, ← hs (n + 1)]
  congr 1
  generalize K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (s (n + 1))))) (dyN K c s n) = X
  rw [K.mul_assoc h X (s (n + 1)), K.mul_comm X (s (n + 1)), ← K.mul_assoc (w (n + 1)) h,
    K.mul_comm (w (n + 1)) h, K.mul_assoc h (w (n + 1))]

theorem cn_hs_step (P : Cone K) (w c k a a' : Nat → R) (h nu M : R) (N : Nat) (hh : P.nn h)
    (h0 : a 0 = K.zero) (h0' : a' 0 = K.zero) (hN : a (N + 1) = K.zero) (hN' : a' (N + 1) = K.zero)
    (step : ∀ n, K.add (a' (n + 1)) (K.neg (a (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a' (n + 1)) (a (n + 1))))))
          (dyN K c (fun i => K.add (a' i) (a i)) n)))
    (hpos : ∀ n, P.nn (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)))
    (hcrit : ∀ n, K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) M = K.mul nu (K.mul (w n) (k n)))
    (hsmall : ∀ n, Le K P (K.add (a' (n + 1)) (a (n + 1))) M)
    (hnuD : ∀ n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n)
      (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))))) :
    Le K P (Ew K w a' N) (Ew K w a N) := by
  have s0 : K.add (a' 0) (a 0) = K.zero := by rw [h0, h0', K.zero_add]
  have sN : K.add (a' (N + 1)) (a (N + 1)) = K.zero := by rw [hN, hN', K.zero_add]
  have hr := small_data K P w c k (fun i => K.add (a' i) (a i)) nu M N s0 sN hpos hcrit hsmall hnuD
  cases hr with
  | intro d hd =>
    refine ⟨K.mul h d, P.nn_mul _ _ hh hd.1, ?_⟩
    rw [cn_hs_identity K w c k a a' (fun i => K.add (a' i) (a i)) h nu N (fun _ => rfl) step,
      K.add_assoc, ← K.distrib]
    have hd2 : K.add (rate K w c k (fun i => K.add (a' i) (a i)) nu N) d = K.zero := hd.2
    rw [hd2, mul_zero K, add_zero']

/-- All time steps: the H^s energy never exceeds its initial value. -/
theorem cn_hs_global (P : Cone K) (w c k : Nat → R) (a : Nat → Nat → R) (h nu M : R) (N : Nat)
    (hh : P.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hN : ∀ t, a t (N + 1) = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hpos : ∀ n, P.nn (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)))
    (hcrit : ∀ n, K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) M = K.mul nu (K.mul (w n) (k n)))
    (hsmall : ∀ t n, Le K P (K.add (a (t + 1) (n + 1)) (a t (n + 1))) M)
    (hnuD : ∀ t n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n)
      (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n))))))) :
    ∀ t, Le K P (Ew K w (a t) N) (Ew K w (a 0) N)
  | 0 => le_refl' K P _
  | t + 1 => le_trans' K P _ _ _
      (cn_hs_step K P w c k (a t) (a (t + 1)) h nu M N hh (h0 t) (h0 (t + 1)) (hN t) (hN (t + 1))
        (step t) hpos hcrit (hsmall t) (hnuD t))
      (cn_hs_global P w c k a h nu M N hh h0 hN step hpos hcrit hsmall hnuD t)

end Ring

end DyadicCN

#print axioms DyadicCN.cn_hs_identity
#print axioms DyadicCN.cn_hs_step
#print axioms DyadicCN.cn_hs_global
