/-
  ns/DyadicLargeData.lean — T37 cycle 688 (goal G401): the supercritical large-data bound of the dyadic model
  in terms of the data alone.

  Lean 4 core plus ns/DyadicLargeEnergy, NSChain.cn_global. For Crank–Nicolson steps of the viscous dyadic model on
  shells 1..N (h, ν, k_n, w_n ≥ 0), the CN energy decay gives a_t(n)² ≤ E₀ = Σ_{n<N} a_0(n+1)² for every t, n
  (NSChain.cn_global with the energy-neutral nonlinearity); so with 4E₀ ≤ A² and the critical threshold M_n ≥ A
  for n ≥ n₀,
    cn_large_data   E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·B,   B = Σ_{n<N} [n < n₀] q_n (4E₀) A,
  every truncation N, every time t; B depends only on the data (E₀, A) and n₀, not on N ≥ n₀.
-/
import ns.DyadicLargeEnergy

namespace DyadicLargeData
open DetChain NSChain DyadicHs DyadicCN DyadicLarge DyadicLargeCN DyadicSmallGlobal DyadicLargeEnergy

section Ring
variable {R : Type} (K : CRing R)

def E0 (a : Nat → Nat → R) (N : Nat) : R := sumN K (fun n => K.mul (a 0 (n + 1)) (a 0 (n + 1))) N

/-- Every mode of every time step is bounded by the initial energy. -/
theorem mode_bound (P : Cone K) (c k : Nat → R) (a : Nat → Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu) (hk : ∀ n, P.nn (k n))
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n))) :
    ∀ t n, Le K P (K.mul (a t n) (a t n)) (E0 K a N) := by
  have g := cn_global K P (fun t n => a t (n + 1)) (fun n => k (n + 1))
    (fun t n => dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n) h nu N hh hnu (fun n => hk (n + 1)) step
    (fun t => dyadic_energy_neutral K c (fun i => K.add (a (t + 1) i) (a t i)) N
      (by show K.add (a (t + 1) 0) (a t 0) = K.zero; rw [h0, h0, K.zero_add])
      (by show K.add (a (t + 1) (N + 1)) (a t (N + 1)) = K.zero
          rw [hz (t + 1) (N + 1) (Nat.le_refl _), hz t (N + 1) (Nat.le_refl _), K.zero_add]))
  have hE0 : P.nn (E0 K a N) := sq_sum_nonneg K P (fun n => a 0 (n + 1)) N
  have zle : ∀ t n, a t n = K.zero → Le K P (K.mul (a t n) (a t n)) (E0 K a N) := by
    intro t n hn
    rw [hn, mul_zero K]
    exact ⟨E0 K a N, hE0, K.zero_add _⟩
  intro t n
  cases n with
  | zero => exact zle t 0 (h0 t)
  | succ m =>
    cases Nat.decLt m N with
    | isTrue hm => exact g.2 t m hm
    | isFalse hm => exact zle t (m + 1) (hz t (m + 1) (Nat.succ_le_succ (Nat.le_of_not_lt hm)))

theorem cn_large_data (O : OrdR K) (w c k M : Nat → R) (a : Nat → Nat → R) (h nu A : R) (n0 N : Nat)
    (hh : O.nn h) (hnu : O.nn nu) (hk : ∀ n, O.nn (k n)) (hw : ∀ n, O.nn (w n))
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hq : ∀ n, O.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (hA2 : Le K O.toCone (four K (E0 K a N)) (K.mul A A)) (hAnn : O.nn A)
    (hM : ∀ n, n0 ≤ n → Le K O.toCone A (M n)) :
    ∀ t, Le K O.toCone (Ew K w (a t) N)
      (K.add (Ew K w (a 0) N) (sumN K (fun _ => K.mul h (headB K w c (four K (E0 K a N)) A n0 N)) t)) :=
  cn_large_energy K O w c k M a h nu A (E0 K a N) n0 N hh h0 (fun t => hz t (N + 1) (Nat.le_refl _)) step hq
    hcrit (mode_bound K O.toCone c k a h nu N hh hnu hk h0 hz step) hA2 hAnn hM
    (fun _ n => O.nn_mul _ _ hnu (O.nn_mul _ _ (hw n) (O.nn_mul _ _ (hk n) (O.nn_sq _))))

end Ring

end DyadicLargeData

#print axioms DyadicLargeData.mode_bound
#print axioms DyadicLargeData.cn_large_data
