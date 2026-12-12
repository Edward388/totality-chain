/-
  ns/DyadicSmallGlobal.lean — T37 cycle 23: global small-data theorem for the discrete critical
  dyadic model.

  Lean 4 core plus NSChain (cn_global, dyadic_energy_neutral) and ns/DyadicCN (cn_hs_global).

  An ordered commutative ring (`OrdR`: a nonnegative cone with totality, antisymmetry and no zero
  divisors) is enough. For the Crank–Nicolson dyadic model on shells 1..N:
    le_of_sq_le          x² ≤ q², q ≥ 0 ⇒ x ≤ q
    small_data_global    if the initial energy is ≤ (M/2)² (M/2 = `half`) and M is the critical
                         threshold ((w_{n+1} − w_n) c_n M = ν w_n k_n), then for every time step t and
                         every truncation N:  E_w(a_t) ≤ E_w(a_0).
                         The energy bound (NSChain.cn_global) keeps every shell ≤ M/2 for all time, so
                         a_t + a_{t+1} ≤ M, and DyadicCN.cn_hs_global applies at every step.
  For λ = 2, s = 1, α = 1/2: initial energy ≤ (ν/6)² ⇒ the H¹ energy of every truncation never
  exceeds its initial value. (Large data at α = 1/2: measured, NS_MAP E4c.)
-/
import ns.DyadicCN

namespace DyadicSmallGlobal
open DetChain NSChain DyadicHs DyadicCN

section Ring
variable {R : Type} (K : CRing R)

structure OrdR (K : CRing R) extends Cone K where
  total : ∀ x y, Le K toCone x y ∨ Le K toCone y x
  antisym : ∀ x y, Le K toCone x y → Le K toCone y x → x = y
  noZD : ∀ x y, K.mul x y = K.zero → x = K.zero ∨ y = K.zero

theorem nn_sum_zero (O : OrdR K) (u v : R) (hu : O.nn u) (hv : O.nn v) (h : K.add u v = K.zero) :
    u = K.zero := by
  apply O.antisym
  · exact ⟨v, hv, h⟩
  · exact ⟨u, hu, K.zero_add u⟩

/-- x² ≤ q² with q ≥ 0 ⇒ x ≤ q. -/
theorem le_of_sq_le (O : OrdR K) (x q : R) (hq : O.nn q)
    (h : Le K O.toCone (K.mul x x) (K.mul q q)) : Le K O.toCone x q := by
  cases O.total x q with
  | inl hl => exact hl
  | inr hg =>
    cases hg with
    | intro d hd =>
      -- x = q + d, d ≥ 0;  x² = q² + d(q + q + d) ≥ q², and x² ≤ q² ⇒ d(q + q + d) = 0
      have ex : K.mul x x = K.add (K.mul q q) (K.mul d (K.add (K.add q q) d)) := by
        rw [← hd.2, right_distrib K, K.distrib, K.distrib, K.distrib, K.distrib]
        rw [K.mul_comm q d]
        generalize K.mul q q = A
        generalize K.mul d q = B
        generalize K.mul d d = C
        -- A + B + (B + C) = A + (B + B + C)
        rw [K.add_assoc A B, ← K.add_assoc B B C]
      have ge : Le K O.toCone (K.mul q q) (K.mul x x) :=
        ⟨_, O.nn_mul _ _ hd.1 (O.nn_add _ _ (O.nn_add _ _ hq hq) hd.1), ex.symm⟩
      have eq := O.antisym _ _ h ge
      have z : K.mul d (K.add (K.add q q) d) = K.zero := by
        apply add_cancel_left K (K.mul q q)
        rw [add_zero', ← ex, eq]
      have d0 : d = K.zero := by
        cases O.noZD _ _ z with
        | inl h0 => exact h0
        | inr h1 =>
          have := nn_sum_zero K O (K.add q q) d (O.nn_add _ _ hq hq) hd.1 h1
          rw [this, K.zero_add] at h1
          exact h1
      rw [← hd.2, d0, add_zero']
      exact le_refl' K O.toCone q

/-- **Global small data, critical dyadic model, every truncation.** -/
theorem small_data_global (O : OrdR K) (w c k : Nat → R) (a : Nat → Nat → R) (h nu M half : R) (N : Nat)
    (hh : O.nn h) (hnu : O.nn nu) (hk : ∀ n, O.nn (k n)) (hw : ∀ n, O.nn (w n)) (hhalf : O.nn half)
    (hM : K.add half half = M)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N ≤ n → a t (n + 1) = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hpos : ∀ n, O.nn (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)))
    (hcrit : ∀ n, K.mul (K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)) M = K.mul nu (K.mul (w n) (k n)))
    (hE0 : Le K O.toCone (sumN K (fun n => K.mul (a 0 (n + 1)) (a 0 (n + 1))) N) (K.mul half half)) :
    ∀ t, Le K O.toCone (Ew K w (a t) N) (Ew K w (a 0) N) := by
  have hN : ∀ t, a t (N + 1) = K.zero := fun t => hz t N (Nat.le_refl N)
  -- energy bound on the shifted sequence b t n = a t (n+1)
  have eb := cn_global K O.toCone (fun t n => a t (n + 1)) (fun n => k (n + 1))
    (fun t n => dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n) h nu N hh hnu (fun n => hk (n + 1))
    (fun t n => step t n)
    (fun t => dyadic_energy_neutral K c (fun i => K.add (a (t + 1) i) (a t i)) N
      (by show K.add (a (t + 1) 0) (a t 0) = K.zero; rw [h0, h0, K.zero_add])
      (by show K.add (a (t + 1) (N + 1)) (a t (N + 1)) = K.zero; rw [hN, hN, K.zero_add]))
  -- every shell, every time: a ≤ half
  have shell : ∀ t n, Le K O.toCone (a t (n + 1)) half := by
    intro t n
    cases Nat.lt_or_ge n N with
    | inl hn =>
      exact le_of_sq_le K O _ half hhalf (le_trans' K O.toCone _ _ _ (eb.2 t n hn) hE0)
    | inr hn =>
      rw [hz t n hn]; exact ⟨half, hhalf, K.zero_add half⟩
  have hsmall : ∀ t n, Le K O.toCone (K.add (a (t + 1) (n + 1)) (a t (n + 1))) M := by
    intro t n
    cases shell (t + 1) n with
    | intro d1 h1 =>
      cases shell t n with
      | intro d2 h2 =>
        refine ⟨K.add d1 d2, O.nn_add _ _ h1.1 h2.1, ?_⟩
        rw [add_mid4 K, h1.2, h2.2, hM]
  exact cn_hs_global K O.toCone w c k a h nu M N hh h0 hN step hpos hcrit hsmall
    (fun t n => O.nn_mul _ _ hnu (O.nn_mul _ _ (hw n) (O.nn_mul _ _ (hk n) (O.nn_sq _))))

end Ring

end DyadicSmallGlobal

#print axioms DyadicSmallGlobal.nn_sum_zero
#print axioms DyadicSmallGlobal.le_of_sq_le
#print axioms DyadicSmallGlobal.small_data_global
