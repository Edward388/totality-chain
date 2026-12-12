/-
  ns/ConvYoung.lean — T37 (goal G859c2-s3k, piece d3a): Young's convolution inequality ℓ¹ ∗ ℓ² ⊂ ℓ² for triad sums,
  without square roots, over an ordered ring. For coefficients c(p,q,r) with c² ≤ δ(p,q,r)·x_p²·z_q (x, z ≥ 0, δ ∈ {0, 1}),
  at most one q for each (p, r) (Σ_q δ ≤ 1) and at most one r for each (p, q) (Σ_r δ ≤ 1):
      Σ_r (Σ_p Σ_q c(p,q,r)·y_q)² ≤ (Σ_p x_p)²·Σ_q z_q·y_q².
  With c = ι(u_p·k_q)δ (one component of the Galerkin force), x_p ≥ ι|u_p|, z_q = |k_q|² and y_q a component of v_q this is
  ‖N‖² ≤ ι²·X²·Z: the force is bounded by the Wiener norm times the enstrophy, uniformly in the truncation.
    dsum_le, conv_inner, conv_young
  Lean 4 core plus ns/TriCS, ns/FourierGalerkin (lsum_swap).
-/
import ns.TriCS

namespace ConvYoung
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic FourierGalerkin ForceBound

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem dsum_le (l : List I) (d : I → R) (g : R) (hg : O.nn g) (h : Le K O.toCone (lsum K d l) K.one) :
    Le K O.toCone (lsum K (fun j => K.mul (d j) g) l) g := by
  have e : lsum K (fun j => K.mul (d j) g) l = K.mul g (lsum K d l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun j => by lib_ring) l
  rw [e]
  exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone g _ _ hg h) (le_of_eq3 K O _ _ (by lib_ring))

/-- the inner Cauchy–Schwarz at fixed p, r -/
theorem conv_inner (l : List I) (c δ : I → I → I → R) (x y z : I → R) (hx : ∀ p, O.nn (x p)) (hz : ∀ q, O.nn (z q))
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (hc : ∀ p q r, Le K O.toCone (K.mul (c p q r) (c p q r)) (K.mul (δ p q r) (K.mul (K.mul (x p) (x p)) (z q)))) (p r : I) :
    Le K O.toCone (K.mul (lsum K (fun q => K.mul (c p q r) (y q)) l) (lsum K (fun q => K.mul (c p q r) (y q)) l))
      (K.mul (lsum K (fun q => K.mul (δ p q r) (x p)) l)
        (lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l)) := by
  have hd : ∀ q, O.nn (δ p q r) := fun q => by
    cases hδ p q r with
    | inl h => rw [h]; exact O.nn_zero
    | inr h => rw [h]; exact RatModel.nn_one' K O.toCone
  refine TriCS.cs_ptw K O _ _ _ (fun q => O.nn_mul _ _ (hd q) (hx p))
    (fun q => O.nn_mul _ _ (O.nn_mul _ _ (hd q) (hx p)) (O.nn_mul _ _ (hz q) (O.nn_sq (y q)))) (fun q => ?_) l
  have m := le_mul_nn K O.toCone (K.mul (y q) (y q)) _ _ (O.nn_sq (y q)) (hc p q r)
  refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ m (le_of_eq3 K O _ _ ?_))
  cases hδ p q r with
  | inl h => rw [h]; lib_ring
  | inr h => rw [h]; lib_ring

/-- **Σ_r (Σ_p Σ_q c·y)² ≤ (Σx)²·Σ z y².** -/
theorem conv_young (l : List I) (c δ : I → I → I → R) (x y z : I → R) (hx : ∀ p, O.nn (x p)) (hz : ∀ q, O.nn (z q))
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (hc : ∀ p q r, Le K O.toCone (K.mul (c p q r) (c p q r)) (K.mul (δ p q r) (K.mul (K.mul (x p) (x p)) (z q))))
    (h1 : ∀ p r, Le K O.toCone (lsum K (fun q => δ p q r) l) K.one)
    (h2 : ∀ p q, Le K O.toCone (lsum K (fun r => δ p q r) l) K.one) :
    Le K O.toCone
      (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (c p q r) (y q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (c p q r) (y q)) l) l)) l)
      (K.mul (K.mul (lsum K x l) (lsum K x l)) (lsum K (fun q => K.mul (z q) (K.mul (y q) (y q))) l)) := by
  have hd : ∀ p q r, O.nn (δ p q r) := fun p q r => by
    cases hδ p q r with
    | inl h => rw [h]; exact O.nn_zero
    | inr h => rw [h]; exact RatModel.nn_one' K O.toCone
  -- Q_r = Σ_p Σ_q δ x_p y_q²
  have hQ : ∀ r, O.nn (lsum K (fun p => lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l) l) :=
    fun r => lsum_nn K O.toCone _ (fun p => lsum_nn K O.toCone _
      (fun q => O.nn_mul _ _ (O.nn_mul _ _ (hd p q r) (hx p)) (O.nn_mul _ _ (hz q) (O.nn_sq (y q)))) l) l
  have hX : O.nn (lsum K x l) := lsum_nn K O.toCone x hx l
  -- for each r: F_r² ≤ X·Q_r
  have step : ∀ r, Le K O.toCone
      (K.mul (lsum K (fun p => lsum K (fun q => K.mul (c p q r) (y q)) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (c p q r) (y q)) l) l))
      (K.mul (lsum K x l) (lsum K (fun p => lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l) l)) := by
    intro r
    have o := TriCS.cs_ptw K O (fun p => lsum K (fun q => K.mul (c p q r) (y q)) l)
      (fun p => lsum K (fun q => K.mul (δ p q r) (x p)) l)
      (fun p => lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l)
      (fun p => lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (hd p q r) (hx p)) l)
      (fun p => lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (hd p q r) (hx p)) (O.nn_mul _ _ (hz q) (O.nn_sq (y q)))) l)
      (fun p => conv_inner K O l c δ x y z hx hz hδ hc p r) l
    have hP : Le K O.toCone (lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (x p)) l) l) (lsum K x l) :=
      lsum_le K O.toCone _ _ (fun p => dsum_le K O l (fun q => δ p q r) (x p) (hx p) (h1 p r)) l
    have m := le_mul_nn K O.toCone _ _ _ (hQ r) hP
    exact le_trans' K O.toCone _ _ _ o (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring))
      (le_trans' K O.toCone _ _ _ m (le_of_eq3 K O _ _ (by lib_ring))))
  have s1 := lsum_le K O.toCone _ _ step l
  rw [lsum_mul_left] at s1
  -- Σ_r Q_r ≤ X·Y
  have sw : lsum K (fun r => lsum K (fun p => lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l) l) l
      = lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (δ p q r) (K.mul (x p) (K.mul (z q) (K.mul (y q) (y q))))) l) l) l := by
    refine (lsum_swap K (fun r p => lsum K (fun q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l) l l).trans ?_
    refine lsum_ext K _ _ (fun p => ?_) l
    refine (lsum_swap K (fun r q => K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q)))) l l).trans ?_
    exact lsum_ext K _ _ (fun q => lsum_ext K _ _ (fun r =>
      show K.mul (K.mul (δ p q r) (x p)) (K.mul (z q) (K.mul (y q) (y q))) = K.mul (δ p q r) (K.mul (x p) (K.mul (z q) (K.mul (y q) (y q)))) by lib_ring) l) l
  have s2 : Le K O.toCone
      (lsum K (fun p => lsum K (fun q => lsum K (fun r => K.mul (δ p q r) (K.mul (x p) (K.mul (z q) (K.mul (y q) (y q))))) l) l) l)
      (lsum K (fun p => lsum K (fun q => K.mul (x p) (K.mul (z q) (K.mul (y q) (y q)))) l) l) :=
    lsum_le K O.toCone _ _ (fun p => lsum_le K O.toCone _ _ (fun q =>
      dsum_le K O l (fun r => δ p q r) _ (O.nn_mul _ _ (hx p) (O.nn_mul _ _ (hz q) (O.nn_sq (y q)))) (h2 p q)) l) l
  have e3 : lsum K (fun p => lsum K (fun q => K.mul (x p) (K.mul (z q) (K.mul (y q) (y q)))) l) l
      = K.mul (lsum K x l) (lsum K (fun q => K.mul (z q) (K.mul (y q) (y q))) l) := by
    have e : ∀ p, lsum K (fun q => K.mul (x p) (K.mul (z q) (K.mul (y q) (y q)))) l
        = K.mul (lsum K (fun q => K.mul (z q) (K.mul (y q) (y q))) l) (x p) := fun p => by
      rw [lsum_mul_left]; lib_ring
    rw [lsum_ext K _ _ e l, lsum_mul_left]
    show K.mul (lsum K (fun q => K.mul (z q) (K.mul (y q) (y q))) l) (lsum K x l) = K.mul (lsum K x l) (lsum K (fun q => K.mul (z q) (K.mul (y q) (y q))) l)
    lib_ring
  rw [sw] at s1
  have m2 := le_mul_nn K O.toCone (lsum K x l) _ _ hX (le_trans' K O.toCone _ _ _ s2 (le_of_eq3 K O _ _ e3))
  exact le_trans' K O.toCone _ _ _ s1 (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ (by lib_ring)))

end Ring

end ConvYoung

#print axioms ConvYoung.dsum_le
#print axioms ConvYoung.conv_inner
#print axioms ConvYoung.conv_young
