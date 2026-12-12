/-
  ns/ForceHm1.lean — T37 G795-P, lemma P5b-ii-c: the H^(-1) norm of the Galerkin force for a divergence-free first
  argument, truncation-uniform. For weights ν_r|k_r|² = 1, signs u_p,j = e_p,j w_p,j (e² = 1, w ≥ 0, w = |u_j|),
  a triad indicator with the triad condition and the sparsity spA, spB (TriadSparse):
      2 Σ_r ν_r |N_r(u, v)|² ≤ ι² · 2 (Σ_j W_j²) (Σ_i B_i),     W_j = Σ_p w_p,j,  B_i = Σ_q (v_q,i)²
  i.e. ‖N(u, v)‖²_{H⁻¹} ≤ ι² ‖u‖²_{Wiener} ‖v‖²_{L²} (NlDivBound.nl_le + ShiftL2.t_l2 on the nine components).
  With Agmon (AgmonOpt: (Σ_j W_j²)² ≤ C·Z·A) this is the bound C ι² E √(Z A) used on high shells (P5b).
    sqT, Q, S9   component squares and their sums
    S9_sum       Σ_r S9(r) = Σ_ij Q_ij
    tq           2 Q_ij ≤ 2 W_j² B_i
    hm1          the statement

  Lean 4 core plus ns/NlDivBound, ns/ShiftL2. Proofs by hand.
-/
import ns.NlDivBound
import ns.ShiftL2

namespace ForceHm1
open DetChain NSChain LibRing FourierGalerkin GalerkinForce NlDivForm PlanarCN DyadicLarge TriadSum

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type} (l : List I)

def sqT (δ : I → I → I → R) (u v : I → V3 R) (fi fj : V3 R → R) (r : I) : R :=
  K.mul (NlDivBound.T K l δ u v r fi fj) (NlDivBound.T K l δ u v r fi fj)

def Q (δ : I → I → I → R) (u v : I → V3 R) (fi fj : V3 R → R) : R :=
  lsum K (fun r => sqT K l δ u v fi fj r) l

def S9 (δ : I → I → I → R) (u v : I → V3 R) (r : I) : R :=
  K.add (K.add (K.add (K.add (sqT K l δ u v V3.x V3.x r) (sqT K l δ u v V3.x V3.y r)) (sqT K l δ u v V3.x V3.z r))
      (K.add (K.add (sqT K l δ u v V3.y V3.x r) (sqT K l δ u v V3.y V3.y r)) (sqT K l δ u v V3.y V3.z r)))
    (K.add (K.add (sqT K l δ u v V3.z V3.x r) (sqT K l δ u v V3.z V3.y r)) (sqT K l δ u v V3.z V3.z r))

theorem le_eq (x y : R) (h : x = y) : Le K P x y := ⟨K.zero, P.nn_zero, by rw [add_zero', h]⟩

theorem S9_sum (δ : I → I → I → R) (u v : I → V3 R) :
    lsum K (fun r => S9 K l δ u v r) l
      = K.add (K.add (K.add (K.add (Q K l δ u v V3.x V3.x) (Q K l δ u v V3.x V3.y)) (Q K l δ u v V3.x V3.z))
          (K.add (K.add (Q K l δ u v V3.y V3.x) (Q K l δ u v V3.y V3.y)) (Q K l δ u v V3.y V3.z)))
        (K.add (K.add (Q K l δ u v V3.z V3.x) (Q K l δ u v V3.z V3.y)) (Q K l δ u v V3.z V3.z)) := by
  unfold S9
  repeat rw [NSChain.lsum_add]
  rfl

theorem tq (δ : I → I → I → R) (u v : I → V3 R) (fi fj : V3 R → R) (e w : I → R)
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one)
    (hw : ∀ p, P.nn (w p)) (ha : ∀ p, fj (u p) = K.mul (e p) (w p)) (he : ∀ p, K.mul (e p) (e p) = K.one) :
    Le K P (K.add (Q K l δ u v fi fj) (Q K l δ u v fi fj))
      (K.add (K.mul (lsum K w l) (K.mul (lsum K w l) (lsum K (fun q => K.mul (fi (v q)) (fi (v q))) l)))
        (K.mul (lsum K w l) (K.mul (lsum K w l) (lsum K (fun q => K.mul (fi (v q)) (fi (v q))) l)))) := by
  have hT : Q K l δ u v fi fj
      = lsum K (fun r => K.mul (lsum K (fun p => K.mul (fj (u p)) (lsum K (fun q => K.mul (δ p q r) (fi (v q))) l)) l)
          (lsum K (fun p => K.mul (fj (u p)) (lsum K (fun q => K.mul (δ p q r) (fi (v q))) l)) l)) l :=
    lsum_ext K _ _ (fun r => by
      show K.mul (NlDivBound.T K l δ u v r fi fj) (NlDivBound.T K l δ u v r fi fj) = _
      rw [YoungTriad.T_eq]) l
  rw [hT]
  exact ShiftL2.t_l2 K P δ (fun p => fj (u p)) e w (fun q => fi (v q)) l h01 spA spB hw ha he

/-- **‖N(u,v)‖²_{H⁻¹} ≤ ι²‖u‖²_W‖v‖²** (doubled), for divergence-free u. -/
theorem hm1 (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (ν : I → R) (ex wx ey wy ez wz : I → R)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one)
    (hνn : ∀ r, P.nn (ν r)) (hν : ∀ r, K.mul (ν r) (dot3 K (k r) (k r)) = K.one)
    (hwx : ∀ p, P.nn (wx p)) (hax : ∀ p, (u p).x = K.mul (ex p) (wx p)) (hex : ∀ p, K.mul (ex p) (ex p) = K.one)
    (hwy : ∀ p, P.nn (wy p)) (hay : ∀ p, (u p).y = K.mul (ey p) (wy p)) (hey : ∀ p, K.mul (ey p) (ey p) = K.one)
    (hwz : ∀ p, P.nn (wz p)) (haz : ∀ p, (u p).z = K.mul (ez p) (wz p)) (hez : ∀ p, K.mul (ez p) (ez p) = K.one) :
    Le K P (K.add (lsum K (fun r => K.mul (ν r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))) l)
        (lsum K (fun r => K.mul (ν r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))) l))
      (K.mul (K.mul ι ι)
        (K.add (K.mul (K.add (K.add (K.mul (lsum K wx l) (lsum K wx l)) (K.mul (lsum K wy l) (lsum K wy l))) (K.mul (lsum K wz l) (lsum K wz l)))
            (K.add (K.add (lsum K (fun q => K.mul (v q).x (v q).x) l) (lsum K (fun q => K.mul (v q).y (v q).y) l)) (lsum K (fun q => K.mul (v q).z (v q).z) l)))
          (K.mul (K.add (K.add (K.mul (lsum K wx l) (lsum K wx l)) (K.mul (lsum K wy l) (lsum K wy l))) (K.mul (lsum K wz l) (lsum K wz l)))
            (K.add (K.add (lsum K (fun q => K.mul (v q).x (v q).x) l) (lsum K (fun q => K.mul (v q).y (v q).y) l)) (lsum K (fun q => K.mul (v q).z (v q).z) l))))) := by
  have h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one := fun p q r =>
    (htri p q r).elim Or.inl (fun h => Or.inr h.1)
  have per : ∀ r, Le K P (K.mul (ν r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r)))
      (K.mul (K.mul ι ι) (S9 K l δ u v r)) := by
    intro r
    have a : Le K P (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))
        (K.mul (K.mul ι ι) (K.mul (dot3 K (k r) (k r)) (S9 K l δ u v r))) :=
      NlDivBound.nl_le K P l δ ι k u v r (fun p q => htri p q r) hdiv
    have b := Riccati.le_mul_left K P _ _ _ (hνn r) a
    refine le_trans' K P _ _ _ b (le_eq K P _ _ ?_)
    have hr := hν r
    generalize dot3 K (k r) (k r) = kk at hr ⊢
    generalize S9 K l δ u v r = S
    rw [show K.mul (ν r) (K.mul (K.mul ι ι) (K.mul kk S)) = K.mul (K.mul ι ι) (K.mul (K.mul (ν r) kk) S) by lib_ring,
      hr, K.one_mul]
  have s1 := TriadSum.lsum_le K P _ _ per l
  rw [NSChain.lsum_mul_left, S9_sum] at s1
  have i2 : P.nn (K.mul ι ι) := P.nn_sq ι
  have t1 := tq K P l δ u v V3.x V3.x ex wx h01 spA spB hwx hax hex
  have t2 := tq K P l δ u v V3.x V3.y ey wy h01 spA spB hwy hay hey
  have t3 := tq K P l δ u v V3.x V3.z ez wz h01 spA spB hwz haz hez
  have t4 := tq K P l δ u v V3.y V3.x ex wx h01 spA spB hwx hax hex
  have t5 := tq K P l δ u v V3.y V3.y ey wy h01 spA spB hwy hay hey
  have t6 := tq K P l δ u v V3.y V3.z ez wz h01 spA spB hwz haz hez
  have t7 := tq K P l δ u v V3.z V3.x ex wx h01 spA spB hwx hax hex
  have t8 := tq K P l δ u v V3.z V3.y ey wy h01 spA spB hwy hay hey
  have t9 := tq K P l δ u v V3.z V3.z ez wz h01 spA spB hwz haz hez
  have t := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (le_add' K P _ _ _ _
    (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ t1 t2) t3) t4) t5) t6) t7) t8) t9
  have tm := Riccati.le_mul_left K P _ _ _ i2 t
  refine le_trans' K P _ _ _ (Riccati.le_add K P _ _ _ _ s1 s1) (le_trans' K P _ _ _ (le_eq K P _ _ ?_)
    (le_trans' K P _ _ _ tm (le_eq K P _ _ ?_)))
  · generalize Q K l δ u v V3.x V3.x = q1
    generalize Q K l δ u v V3.x V3.y = q2
    generalize Q K l δ u v V3.x V3.z = q3
    generalize Q K l δ u v V3.y V3.x = q4
    generalize Q K l δ u v V3.y V3.y = q5
    generalize Q K l δ u v V3.y V3.z = q6
    generalize Q K l δ u v V3.z V3.x = q7
    generalize Q K l δ u v V3.z V3.y = q8
    generalize Q K l δ u v V3.z V3.z = q9
    lib_ring
  · generalize lsum K wx l = Wx
    generalize lsum K wy l = Wy
    generalize lsum K wz l = Wz
    generalize lsum K (fun q => K.mul (v q).x (v q).x) l = Bx
    generalize lsum K (fun q => K.mul (v q).y (v q).y) l = By
    generalize lsum K (fun q => K.mul (v q).z (v q).z) l = Bz
    lib_ring

end ForceHm1

#print axioms ForceHm1.le_eq
#print axioms ForceHm1.S9_sum
#print axioms ForceHm1.tq
#print axioms ForceHm1.hm1
