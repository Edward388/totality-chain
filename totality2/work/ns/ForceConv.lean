/-
  ns/ForceConv.lean — T37 (goal G859c2-s3k, piece d3b): the Galerkin force bounded by a Wiener-type weight times the
  enstrophy-type sum, uniformly in the truncation, over an ordered ring. For the triad force Nl (ns/GalerkinForce) with
  δ ∈ {0, 1}, at most one q for each (p, r) and at most one r for each (p, q), and weights x_p ≥ 0 with ι²|u_p|² ≤ x_p²:
      Σ_r |N_r|² ≤ (Σ_p x_p)²·Σ_q |k_q|²|v_q|²,
  i.e. ‖N(u, v)‖² ≤ ι²‖û‖²_{ℓ¹}·‖∇v‖² — the bound Y ≤ X²·Z of YoungMixed (with v = u).
    coef_le, force_conv
  Lean 4 core plus ns/ConvYoung, ns/GalerkinForce.
-/
import ns.ConvYoung

namespace ForceConv
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic FourierGalerkin ForceBound GalerkinForce

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem coef_le (δ : I → I → I → R) (ι : R) (k u : I → V3 R) (x : I → R)
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (hxu : ∀ p, Le K O.toCone (K.mul (K.mul ι ι) (dot3 K (u p) (u p))) (K.mul (x p) (x p))) (p q r : I) :
    Le K O.toCone (K.mul (coef K δ ι k u p q r) (coef K δ ι k u p q r))
      (K.mul (δ p q r) (K.mul (K.mul (x p) (x p)) (dot3 K (k q) (k q)))) := by
  have m1 := le_mul_nn K O.toCone (K.mul (K.mul (δ p q r) (δ p q r)) (K.mul ι ι)) _ _
    (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq ι)) (dot3_cs K O.toCone (u p) (k q))
  have m2 := le_mul_nn K O.toCone (K.mul (K.mul (δ p q r) (δ p q r)) (dot3 K (k q) (k q))) _ _
    (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone (k q))) (hxu p)
  refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ m1
    (le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ m2 (le_of_eq3 K O _ _ ?_))))
  · show K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q)))) (K.mul (δ p q r) (K.mul ι (dot3 K (u p) (k q))))
      = K.mul (K.mul (K.mul (δ p q r) (δ p q r)) (K.mul ι ι)) (K.mul (dot3 K (u p) (k q)) (dot3 K (u p) (k q)))
    lib_ring
  · cases hδ p q r with
    | inl h => rw [h]; lib_ring
    | inr h => rw [h]; lib_ring

/-- **Σ_r |N_r|² ≤ (Σx)²·Σ_q |k_q|²|v_q|².** -/
theorem force_conv (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (x : I → R) (hx : ∀ p, O.nn (x p))
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (h1 : ∀ p r, Le K O.toCone (lsum K (fun q => δ p q r) l) K.one)
    (h2 : ∀ p q, Le K O.toCone (lsum K (fun r => δ p q r) l) K.one)
    (hxu : ∀ p, Le K O.toCone (K.mul (K.mul ι ι) (dot3 K (u p) (u p))) (K.mul (x p) (x p))) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r)) l)
      (K.mul (K.mul (lsum K x l) (lsum K x l)) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l)) := by
  have hz : ∀ q, O.nn (dot3 K (k q) (k q)) := fun q => dot3_nn K O.toCone (k q)
  have hc := coef_le K O δ ι k u x hδ hxu
  have cx : Le K O.toCone
      (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l)) l)
      (K.mul (K.mul (lsum K x l) (lsum K x l)) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).x (v q).x)) l)) :=
    ConvYoung.conv_young K O l (coef K δ ι k u) δ x (fun q => (v q).x) (fun q => dot3 K (k q) (k q)) hx hz hδ hc h1 h2
  have cy : Le K O.toCone
      (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l)) l)
      (K.mul (K.mul (lsum K x l) (lsum K x l)) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).y (v q).y)) l)) :=
    ConvYoung.conv_young K O l (coef K δ ι k u) δ x (fun q => (v q).y) (fun q => dot3 K (k q) (k q)) hx hz hδ hc h1 h2
  have cz : Le K O.toCone
      (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l)
        (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l)) l)
      (K.mul (K.mul (lsum K x l) (lsum K x l)) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).z (v q).z)) l)) :=
    ConvYoung.conv_young K O l (coef K δ ι k u) δ x (fun q => (v q).z) (fun q => dot3 K (k q) (k q)) hx hz hδ hc h1 h2
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ cx cy) cz
  have eL : lsum K (fun r => dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r)) l
      = K.add (K.add
          (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l)
            (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l)) l)
          (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l)
            (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l)) l))
        (lsum K (fun r => K.mul (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l)
          (lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l)) l) := by
    rw [← lsum_add, ← lsum_add]; rfl
  have eR : lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l
      = K.add (K.add (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).x (v q).x)) l)
          (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).y (v q).y)) l))
        (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (K.mul (v q).z (v q).z)) l) := by
    rw [← lsum_add, ← lsum_add]
    exact lsum_ext K _ _ (fun q => show K.mul (dot3 K (k q) (k q))
        (K.add (K.add (K.mul (v q).x (v q).x) (K.mul (v q).y (v q).y)) (K.mul (v q).z (v q).z))
      = K.add (K.add (K.mul (dot3 K (k q) (k q)) (K.mul (v q).x (v q).x)) (K.mul (dot3 K (k q) (k q)) (K.mul (v q).y (v q).y)))
        (K.mul (dot3 K (k q) (k q)) (K.mul (v q).z (v q).z)) by lib_ring) l
  rw [eL, eR]
  exact le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring))

end Ring

end ForceConv

#print axioms ForceConv.coef_le
#print axioms ForceConv.force_conv
