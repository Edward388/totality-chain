/-
  ns/DyadicHs.lean — T37 cycle 1: the H^s energy of the dyadic model, and small data at the
  critical dissipation.

  Lean 4 core plus NSChain (CRing from DetChain, sumN, dyN, flux, Cone, Le). Hand-written proofs.

  The dyadic model (NSChain.dyN): shell n+1 has the nonlinearity c_n a_n² − c_{n+1} a_{n+1} a_{n+2},
  a_0 = 0 (boundary), a_{N+1} = 0 (truncation), and the flux through shell n is
  g_n = c_n a_n² a_{n+1}. For weights w (w_n = λ^{2sn} gives the H^s energy Σ w_n a_n²):

    weighted_flux   Σ_{n<N} w_{n+1} a_{n+1} N_n(a) = Σ_{n<N} (w_{n+1} − w_n) g_n      (Abel summation;
                    for w ≡ 1 it is NSChain.dyadic_energy_neutral)
    hs_rate         the H^s rate of the viscous model
                       Σ_{n<N} w_{n+1} a_{n+1}(−ν k_{n+1} a_{n+1} + N_n)
                    plus the dissipation of the shells 0..N equals Σ_{n<N} (w_{n+1} − w_n) g_n
    small_data      if (w_{n+1} − w_n) c_n ≥ 0, (w_{n+1} − w_n) c_n M = ν w_n k_n and a_{n+1} ≤ M for
                    every n, then the H^s rate is ≤ 0 (Le … 0): the H^s energy does not increase.
                    For λ = 2, s = 1, dissipation degree α = 1/2 (w = 4^n, c = 2^n, k = 2^n) the
                    condition is 3M = ν: every shell below ν/3 ⇒ H¹ non-increasing, for every N.
    small_data_check  the arithmetic of that instance: (4^{n+1} − 4^n) 2^n = 3 · 4^n 2^n
-/
import NSChain

namespace DyadicHs
open DetChain NSChain

section Ring
variable {R : Type} (K : CRing R)

theorem neg_add' (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply (neg_unique K _ _ _).symm
  rw [add_mid4 K, add_neg' K, add_neg' K, K.zero_add]

/-- The one-step identity of Abel summation:
    w₁(g₀ − g₁) − (w₁ − w₀) g₀ = w₀ g₀ − w₁ g₁. -/
theorem abel_step (w0 w1 g0 g1 : R) :
    K.add (K.mul w1 (K.add g0 (K.neg g1))) (K.neg (K.mul (K.add w1 (K.neg w0)) g0))
      = K.add (K.mul w0 g0) (K.neg (K.mul w1 g1)) := by
  rw [K.distrib, mul_neg' K, right_distrib K, neg_mul_left K, neg_add' K, neg_neg' K, add_mid4 K,
    K.add_neg, K.zero_add, K.add_comm]

/-- Abel summation: Σ w_{n+1}(g_n − g_{n+1}) − Σ (w_{n+1} − w_n) g_n = w_0 g_0 − w_N g_N. -/
theorem abel (w g : Nat → R) : ∀ N,
    K.add (sumN K (fun n => K.mul (w (n + 1)) (K.add (g n) (K.neg (g (n + 1))))) N)
      (K.neg (sumN K (fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (g n)) N))
      = K.add (K.mul (w 0) (g 0)) (K.neg (K.mul (w N) (g N)))
  | 0 => by
    show K.add K.zero (K.neg K.zero) = _
    rw [K.add_neg]
    exact (K.add_neg _).symm
  | N + 1 => by
    show K.add (K.add (sumN K (fun n => K.mul (w (n + 1)) (K.add (g n) (K.neg (g (n + 1))))) N)
        (K.mul (w (N + 1)) (K.add (g N) (K.neg (g (N + 1))))))
      (K.neg (K.add (sumN K (fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (g n)) N)
        (K.mul (K.add (w (N + 1)) (K.neg (w N))) (g N)))) = _
    rw [neg_add' K, add_mid4 K, abel w g N, K.add_assoc, abel_step K]
    rw [← K.add_assoc (K.neg (K.mul (w N) (g N))), add_neg' K, K.zero_add]

/-- The weighted flux identity. -/
theorem weighted_flux (w c a : Nat → R) (N : Nat) (h0 : a 0 = K.zero) (hN : a (N + 1) = K.zero) :
    sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1)) (dyN K c a n))) N
      = sumN K (fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)) N := by
  have e : ∀ n, K.mul (w (n + 1)) (K.mul (a (n + 1)) (dyN K c a n))
      = K.mul (w (n + 1)) (K.add (flux K c a n) (K.neg (flux K c a (n + 1)))) :=
    fun n => by rw [dyadic_term K c a n]
  rw [sumN_ext K _ _ e N]
  have hab := abel K w (flux K c a) N
  have g0 : flux K c a 0 = K.zero := by
    unfold flux
    rw [h0, mul_zero K, mul_zero K, zero_mul']
  have gN : flux K c a N = K.zero := by
    unfold flux
    rw [hN, mul_zero K]
  rw [g0, gN, mul_zero K, mul_zero K, K.add_neg] at hab
  -- X + (−Y) = 0  ⇒  X = Y
  have := neg_unique K _ _ hab
  rw [neg_neg' K] at this
  exact this

/-- Shift of a sum: Σ_{n<N+1} f n = f 0 + Σ_{n<N} f (n+1). -/
theorem sumN_shift (f : Nat → R) : ∀ N,
    sumN K f (N + 1) = K.add (f 0) (sumN K (fun n => f (n + 1)) N)
  | 0 => by
    show K.add K.zero (f 0) = K.add (f 0) K.zero
    exact K.add_comm _ _
  | N + 1 => by
    show K.add (sumN K f (N + 1)) (f (N + 1)) = K.add (f 0) (K.add (sumN K (fun n => f (n + 1)) N) (f (N + 1)))
    rw [sumN_shift f N, K.add_assoc]

/-- The H^s rate: with D_n = ν w_n k_n a_n² (dissipation of shell n),
    Σ_{n<N} w_{n+1} a_{n+1}(−ν k_{n+1} a_{n+1} + N_n) + Σ_{n<N+1} D_n = Σ_{n<N} (w_{n+1} − w_n) g_n. -/
theorem hs_rate (w c k a : Nat → R) (nu : R) (N : Nat) (h0 : a 0 = K.zero)
    (hN : a (N + 1) = K.zero) :
    K.add (sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N)
      (sumN K (fun n => K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))) (N + 1))
      = sumN K (fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)) N := by
  let D : Nat → R := fun n => K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
  have e : ∀ n, K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))
      = K.add (K.neg (D (n + 1))) (K.mul (w (n + 1)) (K.mul (a (n + 1)) (dyN K c a n))) := by
    intro n
    rw [K.distrib, K.distrib, mul_neg' K, mul_neg' K]
    show K.add (K.neg (K.mul (w (n + 1)) (K.mul (a (n + 1)) (K.mul nu (K.mul (k (n + 1)) (a (n + 1)))))))
        (K.mul (w (n + 1)) (K.mul (a (n + 1)) (dyN K c a n)))
      = K.add (K.neg (K.mul nu (K.mul (w (n + 1)) (K.mul (k (n + 1)) (K.mul (a (n + 1)) (a (n + 1)))))))
        (K.mul (w (n + 1)) (K.mul (a (n + 1)) (dyN K c a n)))
    have m : K.mul (w (n + 1)) (K.mul (a (n + 1)) (K.mul nu (K.mul (k (n + 1)) (a (n + 1)))))
        = K.mul nu (K.mul (w (n + 1)) (K.mul (k (n + 1)) (K.mul (a (n + 1)) (a (n + 1))))) := by
      rw [← K.mul_assoc (a (n + 1)), K.mul_comm (a (n + 1)) nu, K.mul_assoc nu,
        ← K.mul_assoc (w (n + 1)) nu, K.mul_comm (w (n + 1)) nu, K.mul_assoc nu]
      rw [← K.mul_assoc (a (n + 1)) (k (n + 1)), K.mul_comm (a (n + 1)) (k (n + 1)),
        K.mul_assoc (k (n + 1))]
    rw [m]
  rw [sumN_ext K _ _ e N, sumN_add, sumN_neg, weighted_flux K w c a N h0 hN, sumN_shift K D N]
  have d0 : D 0 = K.zero := by
    show K.mul nu (K.mul (w 0) (K.mul (k 0) (K.mul (a 0) (a 0)))) = K.zero
    rw [h0, mul_zero K, mul_zero K, mul_zero K, mul_zero K]
  rw [d0, K.zero_add, K.add_comm (K.neg _), K.add_assoc, add_neg' K, add_zero']

/-- Small data at the critical dissipation: the H^s energy does not increase. -/
theorem small_data (P : Cone K) (w c k a : Nat → R) (nu M : R) (N : Nat)
    (h0 : a 0 = K.zero) (hN : a (N + 1) = K.zero)
    (hpos : ∀ n, P.nn (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)))
    (hcrit : ∀ n, K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) M = K.mul nu (K.mul (w n) (k n)))
    (hsmall : ∀ n, Le K P (a (n + 1)) M) (hnuD : ∀ n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n)))))) :
    Le K P (sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N) K.zero := by
  let Rt := sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N
  let D : Nat → R := fun n => K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
  let F : Nat → R := fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)
  -- per shell: F n + (D n − F n) = D n with D n − F n ≥ 0
  have per : ∀ n, ∃ d, P.nn d ∧ K.add (F n) d = D n := by
    intro n
    cases hsmall n with
    | intro e he =>
      let q := K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)
      refine ⟨K.mul (K.mul q (K.mul (a n) (a n))) e,
        P.nn_mul _ _ (P.nn_mul _ _ (hpos n) (P.nn_sq (a n))) he.1, ?_⟩
      -- F n = q a_n² a_{n+1},  D n = q a_n² M
      have hF : F n = K.mul (K.mul q (K.mul (a n) (a n))) (a (n + 1)) := by
        show K.mul (K.add (w (n + 1)) (K.neg (w n))) (K.mul (K.mul (c n) (K.mul (a n) (a n))) (a (n + 1)))
          = K.mul (K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) (K.mul (a n) (a n))) (a (n + 1))
        rw [K.mul_assoc (K.add (w (n + 1)) (K.neg (w n))) (c n), ← K.mul_assoc _ (K.mul (c n) _)]
      have hD : D n = K.mul (K.mul q (K.mul (a n) (a n))) M := by
        show K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
          = K.mul (K.mul q (K.mul (a n) (a n))) M
        show K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
          = K.mul (K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) (K.mul (a n) (a n))) M
        rw [K.mul_assoc (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) (K.mul (a n) (a n)) M,
          K.mul_comm (K.mul (a n) (a n)) M, ← K.mul_assoc _ M (K.mul (a n) (a n)), hcrit n,
          K.mul_assoc nu, K.mul_assoc (w n)]
      rw [hF, hD, ← K.distrib, he.2]
  -- Σ F + Σ d = Σ_{n<N} D ≤ Σ_{n<N+1} D, and Rt + Σ_{n<N+1} D = Σ F
  have sumPer : ∀ M', ∃ d, P.nn d ∧ K.add (sumN K F M') d = sumN K D M' := by
    intro M'
    induction M' with
    | zero => exact ⟨K.zero, P.nn_zero, add_zero' K _⟩
    | succ M' ih =>
      cases ih with
      | intro d hd =>
        cases per M' with
        | intro d' hd' =>
          refine ⟨K.add d d', P.nn_add _ _ hd.1 hd'.1, ?_⟩
          show K.add (K.add (sumN K F M') (F M')) (K.add d d') = K.add (sumN K D M') (D M')
          rw [add_mid4 K, hd.2, hd'.2]
  have hr := hs_rate K w c k a nu N h0 hN
  cases sumPer N with
  | intro d hd =>
    -- Rt + (Σ_{<N} D + D_N) = Σ F ;  Σ F + d = Σ_{<N} D  ⇒  Rt + (d + D_N) + Σ F = Σ F
    refine ⟨K.add d (D N), P.nn_add _ _ hd.1 (hnuD N), ?_⟩
    show K.add Rt (K.add d (D N)) = K.zero
    have hr' : K.add Rt (K.add (sumN K D N) (D N)) = sumN K F N := hr
    rw [← hd.2] at hr'
    -- Rt + ((ΣF + d) + D_N) = ΣF
    apply add_cancel_left K (sumN K F N)
    rw [add_zero']
    rw [← K.add_assoc (sumN K F N) Rt, K.add_comm (sumN K F N) Rt, K.add_assoc Rt,
      ← K.add_assoc (sumN K F N) d]
    exact hr'

end Ring

/-- The instance λ = 2, s = 1, α = 1/2: (4^{n+1} − 4^n)·2^n = 3·4^n·2^n (checked for n < 12). -/
theorem small_data_check :
    (List.range 12).all (fun n => Nat.beq ((4 ^ (n + 1) - 4 ^ n) * 2 ^ n) (3 * (4 ^ n * 2 ^ n))) = true := rfl

end DyadicHs

#print axioms DyadicHs.neg_add'
#print axioms DyadicHs.abel_step
#print axioms DyadicHs.abel
#print axioms DyadicHs.weighted_flux
#print axioms DyadicHs.sumN_shift
#print axioms DyadicHs.hs_rate
#print axioms DyadicHs.small_data
#print axioms DyadicHs.small_data_check
