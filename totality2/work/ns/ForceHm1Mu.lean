/-
  ns/ForceHm1Mu.lean — T37 G795-P, lemma P5b-c (first part): the H^(-1) force bound with Cauchy–Schwarz weights
  instead of absolute values (no |·| needed over an ordered field). For weights μ_p ν_p = 1:
      young_mu   Σ_r (Σ_p a_p S_p(r))² ≤ (Σ_p μ_p² a_p²)·(Σ_p ν_p²)·B          (Σ_r S_p(r)² ≤ B)
      tq_mu      Q_ij ≤ (Σ_p μ_p²(u_p,j)²)·(Σ ν²)·Σ_q (v_q,i)²                (triad shift, ShiftL2)
      hm1_mu     Σ_r ν'_r|N_r(u, v)|² ≤ ι²·(Σ_p μ_p²|u_p|²)·(Σ_p ν_p²)·Σ_q|v_q|²   (ν'_r|k_r|² = 1, div u = 0)
  With the Agmon cut weights μ of ForceAgmon, (Σ μ²|u|²)(Σ ν²) ≤ (Z + A/(K+2)²)·108(2K+3) ≈ √(Z·A): the H^(-1) norm
  of the force is ≲ ι²√(ZA)·‖v‖², uniformly in the truncation.

  Lean 4 core plus ns/ForceHm1, ns/SumCS. Proofs by hand.
-/
import ns.ForceHm1
import ns.SumCS

namespace ForceHm1Mu
open DetChain NSChain LibRing FourierGalerkin GalerkinForce NlDivForm PlanarCN DyadicLarge TriadSum ForceHm1

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

/-- **Young with Cauchy–Schwarz weights.** -/
theorem young_mu (a μ ν : I → R) (S : I → I → R) (L M : List I) (B : R)
    (hμν : ∀ p, K.mul (μ p) (ν p) = K.one) (hS : ∀ p, Le K P (lsum K (fun r => K.mul (S p r) (S p r)) M) B) :
    Le K P (lsum K (fun r => K.mul (lsum K (fun p => K.mul (a p) (S p r)) L) (lsum K (fun p => K.mul (a p) (S p r)) L)) M)
      (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (a p) (a p))) L) (K.mul (lsum K (fun p => K.mul (ν p) (ν p)) L) B)) := by
  have per : ∀ r, Le K P (K.mul (lsum K (fun p => K.mul (a p) (S p r)) L) (lsum K (fun p => K.mul (a p) (S p r)) L))
      (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (a p) (a p))) L)
        (lsum K (fun p => K.mul (K.mul (ν p) (ν p)) (K.mul (S p r) (S p r))) L)) := by
    intro r
    have e1 : lsum K (fun p => K.mul (a p) (S p r)) L = lsum K (fun p => K.mul (K.mul (μ p) (a p)) (K.mul (ν p) (S p r))) L :=
      lsum_ext K _ _ (fun p => by
        rw [show K.mul (K.mul (μ p) (a p)) (K.mul (ν p) (S p r)) = K.mul (K.mul (μ p) (ν p)) (K.mul (a p) (S p r)) by lib_ring,
          hμν p, K.one_mul]) L
    have c : Le K P (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (a p)) (K.mul (ν p) (S p r))) L)
          (lsum K (fun p => K.mul (K.mul (μ p) (a p)) (K.mul (ν p) (S p r))) L))
        (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (a p)) (K.mul (μ p) (a p))) L)
          (lsum K (fun p => K.mul (K.mul (ν p) (S p r)) (K.mul (ν p) (S p r))) L)) :=
      SumCS.cs_sum K P (fun p => K.mul (μ p) (a p)) (fun p => K.mul (ν p) (S p r)) L
    rw [← e1, lsum_ext K (fun p => K.mul (K.mul (μ p) (a p)) (K.mul (μ p) (a p)))
        (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (a p) (a p))) (fun p => by lib_ring) L,
      lsum_ext K (fun p => K.mul (K.mul (ν p) (S p r)) (K.mul (ν p) (S p r)))
        (fun p => K.mul (K.mul (ν p) (ν p)) (K.mul (S p r) (S p r))) (fun p => by lib_ring) L] at c
    exact c
  have s1 := TriadSum.lsum_le K P _ _ per M
  rw [NSChain.lsum_mul_left] at s1
  have Mn : P.nn (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (a p) (a p))) L) :=
    lsum_nn K P _ (fun p => P.nn_mul _ _ (P.nn_sq _) (P.nn_sq _)) L
  exact le_trans' K P _ _ _ s1 (Riccati.le_mul_left K P _ _ _ Mn
    (YoungTriad.sum_bound K P (fun p => K.mul (ν p) (ν p)) S L M B (fun p => P.nn_sq _) hS))

theorem tq_mu (l : List I) (δ : I → I → I → R) (u v : I → V3 R) (fi fj : V3 R → R) (μ ν : I → R)
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one)
    (hμν : ∀ p, K.mul (μ p) (ν p) = K.one) :
    Le K P (Q K l δ u v fi fj)
      (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (fj (u p)) (fj (u p)))) l)
        (K.mul (lsum K (fun p => K.mul (ν p) (ν p)) l) (lsum K (fun q => K.mul (fi (v q)) (fi (v q))) l))) := by
  have hT : Q K l δ u v fi fj
      = lsum K (fun r => K.mul (lsum K (fun p => K.mul (fj (u p)) (lsum K (fun q => K.mul (δ p q r) (fi (v q))) l)) l)
          (lsum K (fun p => K.mul (fj (u p)) (lsum K (fun q => K.mul (δ p q r) (fi (v q))) l)) l)) l :=
    lsum_ext K _ _ (fun r => by
      show K.mul (NlDivBound.T K l δ u v r fi fj) (NlDivBound.T K l δ u v r fi fj) = _
      rw [YoungTriad.T_eq]) l
  rw [hT]
  exact young_mu K P (fun p => fj (u p)) μ ν (fun p r => lsum K (fun q => K.mul (δ p q r) (fi (v q))) l) l l _ hμν
    (fun p => ShiftL2.shift_l2 K P δ (fun q => fi (v q)) l p (fun q r => h01 p q r) (spA p) (spB p))

/-- **‖N(u,v)‖²_{H⁻¹} ≤ ι²(Σμ²|u|²)(Σν²)‖v‖²** for divergence-free u. -/
theorem hm1_mu (l : List I) (δ : I → I → I → R) (ι : R) (k u v : I → V3 R) (νr μ ν : I → R)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ add3 K (k q) (k r) = neg3 K (k p)))
    (hdiv : ∀ p, dot3 K (u p) (k p) = K.zero)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one)
    (hνn : ∀ r, P.nn (νr r)) (hν : ∀ r, K.mul (νr r) (dot3 K (k r) (k r)) = K.one)
    (hμν : ∀ p, K.mul (μ p) (ν p) = K.one) :
    Le K P (lsum K (fun r => K.mul (νr r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r))) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l)
        (K.mul (lsum K (fun p => K.mul (ν p) (ν p)) l) (lsum K (fun q => dot3 K (v q) (v q)) l)))) := by
  have h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one := fun p q r =>
    (htri p q r).elim Or.inl (fun h => Or.inr h.1)
  have per : ∀ r, Le K P (K.mul (νr r) (dot3 K (Nl K l δ ι k u v r) (Nl K l δ ι k u v r)))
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
    rw [show K.mul (νr r) (K.mul (K.mul ι ι) (K.mul kk S)) = K.mul (K.mul ι ι) (K.mul (K.mul (νr r) kk) S) by lib_ring,
      hr, K.one_mul]
  have s1 := TriadSum.lsum_le K P _ _ per l
  rw [NSChain.lsum_mul_left, S9_sum] at s1
  have t1 := tq_mu K P l δ u v V3.x V3.x μ ν h01 spA spB hμν
  have t2 := tq_mu K P l δ u v V3.x V3.y μ ν h01 spA spB hμν
  have t3 := tq_mu K P l δ u v V3.x V3.z μ ν h01 spA spB hμν
  have t4 := tq_mu K P l δ u v V3.y V3.x μ ν h01 spA spB hμν
  have t5 := tq_mu K P l δ u v V3.y V3.y μ ν h01 spA spB hμν
  have t6 := tq_mu K P l δ u v V3.y V3.z μ ν h01 spA spB hμν
  have t7 := tq_mu K P l δ u v V3.z V3.x μ ν h01 spA spB hμν
  have t8 := tq_mu K P l δ u v V3.z V3.y μ ν h01 spA spB hμν
  have t9 := tq_mu K P l δ u v V3.z V3.z μ ν h01 spA spB hμν
  have t := le_add' K P _ _ _ _ (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ t1 t2) t3)
    (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ t4 t5) t6)
  have t' := le_add' K P _ _ _ _ t (le_add' K P _ _ _ _ (le_add' K P _ _ _ _ t7 t8) t9)
  have tm := Riccati.le_mul_left K P _ _ _ (P.nn_sq ι) t'
  refine le_trans' K P _ _ _ s1 (le_trans' K P _ _ _ tm (le_eq K P _ _ ?_))
  have eu : lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (dot3 K (u p) (u p))) l
      = K.add (K.add (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).x (u p).x)) l)
          (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).y (u p).y)) l))
        (lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).z (u p).z)) l) := by
    rw [← NSChain.lsum_add, ← NSChain.lsum_add]
    exact lsum_ext K _ _ (fun p => by unfold dot3; lib_ring) l
  have ev : lsum K (fun q => dot3 K (v q) (v q)) l
      = K.add (K.add (lsum K (fun q => K.mul (v q).x (v q).x) l) (lsum K (fun q => K.mul (v q).y (v q).y) l))
        (lsum K (fun q => K.mul (v q).z (v q).z) l) := by
    rw [← NSChain.lsum_add, ← NSChain.lsum_add]
    exact lsum_ext K _ _ (fun q => rfl) l
  rw [eu, ev]
  generalize lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).x (u p).x)) l = Ux
  generalize lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).y (u p).y)) l = Uy
  generalize lsum K (fun p => K.mul (K.mul (μ p) (μ p)) (K.mul (u p).z (u p).z)) l = Uz
  generalize lsum K (fun q => K.mul (v q).x (v q).x) l = Bx
  generalize lsum K (fun q => K.mul (v q).y (v q).y) l = By
  generalize lsum K (fun q => K.mul (v q).z (v q).z) l = Bz
  generalize lsum K (fun p => K.mul (ν p) (ν p)) l = N
  lib_ring

end ForceHm1Mu

#print axioms ForceHm1Mu.young_mu
#print axioms ForceHm1Mu.tq_mu
#print axioms ForceHm1Mu.hm1_mu
