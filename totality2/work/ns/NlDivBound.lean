/-
  ns/NlDivBound.lean — T37 G795-P, lemma P5b-i2: the H^(-1)-type pointwise bound of the Galerkin force for a
  divergence-free first argument. With T_r,ij = Σ_p Σ_q δ_pqr (u_p)_j (v_q)_i (NlDivForm):
      N_r(u, v)_i = −ι Σ_j (k_r)_j T_r,ij,       |N_r|² ≤ ι² |k_r|² Σ_ij T_r,ij²
  (row Cauchy–Schwarz by the Lagrange identity). Summed with weight 1/|k_r|² this bounds the H^(-1) norm of the
  force by ι² Σ_r ‖T_r‖² — the discrete ‖v ⊗ u‖² (P5b-ii is its Ladyzhenskaya bound).
    G_mul, G_lin3   linearity of the double mode sum
    nl_x, nl_y, nl_z  the components
    cs3             (k·a)² ≤ |k|²|a|²
    nl_le           the statement

  Lean 4 core plus ns/NlDivForm, ns/PlanarCN (d3nn). Proofs by hand.
-/
import ns.NlDivForm
import ns.PlanarCN
import ns.DyadicLarge

namespace NlDivBound
open DetChain NSChain LibRing FourierGalerkin GalerkinForce NlDivForm PlanarCN DyadicLarge

section Gen
variable {R : Type} (K : CRing R) {I : Type} (l : List I)

def T (δ : I → I → I → R) (u v : I → V3 R) (r : I) (fi fj : V3 R → R) : R :=
  lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (K.mul (fj (u p)) (fi (v q)))) l) l

theorem G_mul (c : R) (f : I → I → R) :
    lsum K (fun p => lsum K (fun q => K.mul c (f p q)) l) l = K.mul c (lsum K (fun p => lsum K (fun q => f p q) l) l) := by
  rw [lsum_ext K _ (fun p => K.mul c (lsum K (fun q => f p q) l)) (fun p => lsum_mul_left K c (f p) l) l]
  exact lsum_mul_left K c _ l

theorem G_lin3 (a b c : R) (f1 f2 f3 : I → I → R) :
    lsum K (fun p => lsum K (fun q => K.add (K.add (K.mul a (f1 p q)) (K.mul b (f2 p q))) (K.mul c (f3 p q))) l) l
      = K.add (K.add (K.mul a (lsum K (fun p => lsum K (fun q => f1 p q) l) l))
          (K.mul b (lsum K (fun p => lsum K (fun q => f2 p q) l) l)))
        (K.mul c (lsum K (fun p => lsum K (fun q => f3 p q) l) l)) := by
  rw [lsum_ext K _ (fun p => K.add (K.add (K.mul a (lsum K (fun q => f1 p q) l)) (K.mul b (lsum K (fun q => f2 p q) l)))
      (K.mul c (lsum K (fun q => f3 p q) l)))
    (fun p => by rw [lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left]) l]
  rw [lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left]

theorem nl_x (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (htri : ∀ p q, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero) :
    (Nl K l δ ι k u v r).x = K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z))) := by
  show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).x) l) l = _
  rw [lsum_ext K _ (fun p => lsum K (fun q => K.mul (K.neg ι) (K.add (K.add
      (K.mul (k r).x (K.mul (δ p q r) (K.mul (V3.x (u p)) (V3.x (v q)))))
      (K.mul (k r).y (K.mul (δ p q r) (K.mul (V3.y (u p)) (V3.x (v q))))))
      (K.mul (k r).z (K.mul (δ p q r) (K.mul (V3.z (u p)) (V3.x (v q))))))) l)
    (fun p => lsum_ext K _ _ (fun q => by
      rw [coef_div K δ ι k u p q r (htri p q) (hdiv p)]
      unfold dot3
      lib_ring) l) l]
  rw [G_mul, G_lin3]
  rfl

theorem nl_y (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (htri : ∀ p q, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero) :
    (Nl K l δ ι k u v r).y = K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z))) := by
  show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).y) l) l = _
  rw [lsum_ext K _ (fun p => lsum K (fun q => K.mul (K.neg ι) (K.add (K.add
      (K.mul (k r).x (K.mul (δ p q r) (K.mul (V3.x (u p)) (V3.y (v q)))))
      (K.mul (k r).y (K.mul (δ p q r) (K.mul (V3.y (u p)) (V3.y (v q))))))
      (K.mul (k r).z (K.mul (δ p q r) (K.mul (V3.z (u p)) (V3.y (v q))))))) l)
    (fun p => lsum_ext K _ _ (fun q => by
      rw [coef_div K δ ι k u p q r (htri p q) (hdiv p)]
      unfold dot3
      lib_ring) l) l]
  rw [G_mul, G_lin3]
  rfl

theorem nl_z (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (htri : ∀ p q, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero) :
    (Nl K l δ ι k u v r).z = K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z))) := by
  show lsum K (fun p => lsum K (fun q => K.mul (coef K δ ι k u p q r) (v q).z) l) l = _
  rw [lsum_ext K _ (fun p => lsum K (fun q => K.mul (K.neg ι) (K.add (K.add
      (K.mul (k r).x (K.mul (δ p q r) (K.mul (V3.x (u p)) (V3.z (v q)))))
      (K.mul (k r).y (K.mul (δ p q r) (K.mul (V3.y (u p)) (V3.z (v q))))))
      (K.mul (k r).z (K.mul (δ p q r) (K.mul (V3.z (u p)) (V3.z (v q))))))) l)
    (fun p => lsum_ext K _ _ (fun q => by
      rw [coef_div K δ ι k u p q r (htri p q) (hdiv p)]
      unfold dot3
      lib_ring) l) l]
  rw [G_mul, G_lin3]
  rfl

end Gen

section Cone
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type} (l : List I)

theorem cs3 (k1 k2 k3 a b c : R) :
    Le K P (K.mul (K.add (K.add (K.mul k1 a) (K.mul k2 b)) (K.mul k3 c)) (K.add (K.add (K.mul k1 a) (K.mul k2 b)) (K.mul k3 c)))
      (K.mul (K.add (K.add (K.mul k1 k1) (K.mul k2 k2)) (K.mul k3 k3)) (K.add (K.add (K.mul a a) (K.mul b b)) (K.mul c c))) :=
  ⟨K.add (K.add (K.mul (K.add (K.mul k1 b) (K.neg (K.mul k2 a))) (K.add (K.mul k1 b) (K.neg (K.mul k2 a))))
      (K.mul (K.add (K.mul k1 c) (K.neg (K.mul k3 a))) (K.add (K.mul k1 c) (K.neg (K.mul k3 a)))))
      (K.mul (K.add (K.mul k2 c) (K.neg (K.mul k3 b))) (K.add (K.mul k2 c) (K.neg (K.mul k3 b)))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _), by lib_ring⟩

/-- **|N_r|² ≤ ι²|k_r|²‖T_r‖²** for divergence-free u. -/
theorem nl_le (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (r : I)
    (htri : ∀ p q, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero) :
    Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
      (K.mul (K.mul ι ι) (K.mul (dot3 K (k r) (k r)) (K.add (K.add (K.add (K.add (K.mul (T K l δ u v r V3.x V3.x) (T K l δ u v r V3.x V3.x)) (K.mul (T K l δ u v r V3.x V3.y) (T K l δ u v r V3.x V3.y))) (K.mul (T K l δ u v r V3.x V3.z) (T K l δ u v r V3.x V3.z))) (K.add (K.add (K.mul (T K l δ u v r V3.y V3.x) (T K l δ u v r V3.y V3.x)) (K.mul (T K l δ u v r V3.y V3.y) (T K l δ u v r V3.y V3.y))) (K.mul (T K l δ u v r V3.y V3.z) (T K l δ u v r V3.y V3.z)))) (K.add (K.add (K.mul (T K l δ u v r V3.z V3.x) (T K l δ u v r V3.z V3.x)) (K.mul (T K l δ u v r V3.z V3.y) (T K l δ u v r V3.z V3.y))) (K.mul (T K l δ u v r V3.z V3.z) (T K l δ u v r V3.z V3.z)))))) := by
  have cx := cs3 K P (k r).x (k r).y (k r).z (T K l δ u v r V3.x V3.x) (T K l δ u v r V3.x V3.y) (T K l δ u v r V3.x V3.z)
  have cy := cs3 K P (k r).x (k r).y (k r).z (T K l δ u v r V3.y V3.x) (T K l δ u v r V3.y V3.y) (T K l δ u v r V3.y V3.z)
  have cz := cs3 K P (k r).x (k r).y (k r).z (T K l δ u v r V3.z V3.x) (T K l δ u v r V3.z V3.y) (T K l δ u v r V3.z V3.z)
  have s := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ cx cy) cz
  have s2 := le_mul_nn K P (K.mul ι ι) _ _ (P.nn_sq ι) s
  show Le K P (K.add (K.add (K.mul (Nl K l δ ι k u v r).x (Nl K l δ ι k u v r).x) (K.mul (Nl K l δ ι k u v r).y (Nl K l δ ι k u v r).y))
    (K.mul (Nl K l δ ι k u v r).z (Nl K l δ ι k u v r).z)) _
  rw [nl_x K l δ ι k u v r htri hdiv, nl_y K l δ ι k u v r htri hdiv, nl_z K l δ ι k u v r htri hdiv]
  have e1 : (K.add (K.add (K.mul (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z)))) (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z))))) (K.mul (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z)))) (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z)))))) (K.mul (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z)))) (K.mul (K.neg ι) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z)))))) = (K.mul (K.mul ι ι) (K.add (K.add (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z)))) (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z))))) (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z)))))) := by
    generalize (T K l δ u v r V3.x V3.x) = txx
    generalize (T K l δ u v r V3.x V3.y) = txy
    generalize (T K l δ u v r V3.x V3.z) = txz
    generalize (T K l δ u v r V3.y V3.x) = tyx
    generalize (T K l δ u v r V3.y V3.y) = tyy
    generalize (T K l δ u v r V3.y V3.z) = tyz
    generalize (T K l δ u v r V3.z V3.x) = tzx
    generalize (T K l δ u v r V3.z V3.y) = tzy
    generalize (T K l δ u v r V3.z V3.z) = tzz
    generalize (k r).x = k1
    generalize (k r).y = k2
    generalize (k r).z = k3
    lib_ring
  have e2 : (K.mul (K.mul ι ι) (K.add (K.add (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.x V3.x) (T K l δ u v r V3.x V3.x)) (K.mul (T K l δ u v r V3.x V3.y) (T K l δ u v r V3.x V3.y))) (K.mul (T K l δ u v r V3.x V3.z) (T K l δ u v r V3.x V3.z)))) (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.y V3.x) (T K l δ u v r V3.y V3.x)) (K.mul (T K l δ u v r V3.y V3.y) (T K l δ u v r V3.y V3.y))) (K.mul (T K l δ u v r V3.y V3.z) (T K l δ u v r V3.y V3.z))))) (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.z V3.x) (T K l δ u v r V3.z V3.x)) (K.mul (T K l δ u v r V3.z V3.y) (T K l δ u v r V3.z V3.y))) (K.mul (T K l δ u v r V3.z V3.z) (T K l δ u v r V3.z V3.z)))))) = (K.mul (K.mul ι ι) (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.add (K.add (K.mul (T K l δ u v r V3.x V3.x) (T K l δ u v r V3.x V3.x)) (K.mul (T K l δ u v r V3.x V3.y) (T K l δ u v r V3.x V3.y))) (K.mul (T K l δ u v r V3.x V3.z) (T K l δ u v r V3.x V3.z))) (K.add (K.add (K.mul (T K l δ u v r V3.y V3.x) (T K l δ u v r V3.y V3.x)) (K.mul (T K l δ u v r V3.y V3.y) (T K l δ u v r V3.y V3.y))) (K.mul (T K l δ u v r V3.y V3.z) (T K l δ u v r V3.y V3.z)))) (K.add (K.add (K.mul (T K l δ u v r V3.z V3.x) (T K l δ u v r V3.z V3.x)) (K.mul (T K l δ u v r V3.z V3.y) (T K l δ u v r V3.z V3.y))) (K.mul (T K l δ u v r V3.z V3.z) (T K l δ u v r V3.z V3.z)))))) := by
    generalize (T K l δ u v r V3.x V3.x) = txx
    generalize (T K l δ u v r V3.x V3.y) = txy
    generalize (T K l δ u v r V3.x V3.z) = txz
    generalize (T K l δ u v r V3.y V3.x) = tyx
    generalize (T K l δ u v r V3.y V3.y) = tyy
    generalize (T K l δ u v r V3.y V3.z) = tyz
    generalize (T K l δ u v r V3.z V3.x) = tzx
    generalize (T K l δ u v r V3.z V3.y) = tzy
    generalize (T K l δ u v r V3.z V3.z) = tzz
    generalize (k r).x = k1
    generalize (k r).y = k2
    generalize (k r).z = k3
    lib_ring
  have s3 : Le K P (K.mul (K.mul ι ι) (K.add (K.add (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.x V3.x)) (K.mul (k r).y (T K l δ u v r V3.x V3.y))) (K.mul (k r).z (T K l δ u v r V3.x V3.z)))) (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.y V3.x)) (K.mul (k r).y (T K l δ u v r V3.y V3.y))) (K.mul (k r).z (T K l δ u v r V3.y V3.z))))) (K.mul (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z))) (K.add (K.add (K.mul (k r).x (T K l δ u v r V3.z V3.x)) (K.mul (k r).y (T K l δ u v r V3.z V3.y))) (K.mul (k r).z (T K l δ u v r V3.z V3.z)))))) (K.mul (K.mul ι ι) (K.add (K.add (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.x V3.x) (T K l δ u v r V3.x V3.x)) (K.mul (T K l δ u v r V3.x V3.y) (T K l δ u v r V3.x V3.y))) (K.mul (T K l δ u v r V3.x V3.z) (T K l δ u v r V3.x V3.z)))) (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.y V3.x) (T K l δ u v r V3.y V3.x)) (K.mul (T K l δ u v r V3.y V3.y) (T K l δ u v r V3.y V3.y))) (K.mul (T K l δ u v r V3.y V3.z) (T K l δ u v r V3.y V3.z))))) (K.mul (K.add (K.add (K.mul (k r).x (k r).x) (K.mul (k r).y (k r).y)) (K.mul (k r).z (k r).z)) (K.add (K.add (K.mul (T K l δ u v r V3.z V3.x) (T K l δ u v r V3.z V3.x)) (K.mul (T K l δ u v r V3.z V3.y) (T K l δ u v r V3.z V3.y))) (K.mul (T K l δ u v r V3.z V3.z) (T K l δ u v r V3.z V3.z)))))) := s2
  rw [← e1, e2] at s3
  exact s3

end Cone
end NlDivBound

#print axioms NlDivBound.G_mul
#print axioms NlDivBound.G_lin3
#print axioms NlDivBound.nl_x
#print axioms NlDivBound.nl_y
#print axioms NlDivBound.nl_z
#print axioms NlDivBound.cs3
#print axioms NlDivBound.nl_le
