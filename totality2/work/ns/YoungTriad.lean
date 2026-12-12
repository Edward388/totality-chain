/-
  ns/YoungTriad.lean — T37 G795-P, lemma P5b-ii (first part): the ℓ¹ × ℓ² Young inequality for the tensor
  T_r = Σ_p a_p S_p(r) of NlDivBound, with S_p(r) = Σ_q δ_pqr b_q the shifted second factor.
  For a_p = e_p w_p (e_p² = 1, w_p ≥ 0, i.e. w = |a|) and Σ_r S_p(r)² ≤ B for every p:
      2 Σ_r (Σ_p a_p S_p(r))² ≤ 2 (Σ_p w_p)² B          (‖a * b‖₂ ≤ ‖a‖₁ ‖b‖₂, B = ‖b‖₂²)
  With Agmon's ‖a‖₁² ≤ C√(Z·A) (AgmonOpt) this bounds Σ_r ‖T_r‖², hence the H^(-1) norm of the force,
  truncation-uniformly.
    sum_bound   Σ_r Σ_p w_p S_p(r)² ≤ (Σ w) B
    young_triad the inequality above
    T_eq        NlDivBound.T as Σ_p a_p S_p(r)

  Lean 4 core plus ns/WeightedJensen, ns/TriadSum, ns/NlDivBound. Proofs by hand.
-/
import ns.WeightedJensen
import ns.TriadSum
import ns.NlDivBound

namespace YoungTriad
open DetChain NSChain LibRing TriadSum WeightedJensen FourierGalerkin

variable {R : Type} (K : CRing R) {I : Type}

theorem sum_bound (P : Cone K) (w : I → R) (S : I → I → R) (l m : List I) (B : R)
    (hw : ∀ p, P.nn (w p)) (hS : ∀ p, Le K P (lsum K (fun r => K.mul (S p r) (S p r)) m) B) :
    Le K P (lsum K (fun r => lsum K (fun p => K.mul (w p) (K.mul (S p r) (S p r))) l) m)
      (K.mul (lsum K w l) B) := by
  rw [show lsum K (fun r => lsum K (fun p => K.mul (w p) (K.mul (S p r) (S p r))) l) m
      = lsum K (fun p => lsum K (fun r => K.mul (w p) (K.mul (S p r) (S p r))) m) l
      from (FourierGalerkin.lsum_swap K (fun p r => K.mul (w p) (K.mul (S p r) (S p r))) l m).symm]
  rw [lsum_ext K _ (fun p => K.mul (w p) (lsum K (fun r => K.mul (S p r) (S p r)) m))
    (fun p => lsum_mul_left K (w p) _ m) l]
  refine le_trans' K P _ _ _ (lsum_le K P _ (fun p => K.mul (w p) B)
    (fun p => Riccati.le_mul_left K P _ _ _ (hw p) (hS p)) l) ⟨K.zero, P.nn_zero, ?_⟩
  rw [lsum_ext K _ (fun p => K.mul B (w p)) (fun p => K.mul_comm _ _) l, lsum_mul_left,
    K.mul_comm B (lsum K w l)]
  exact add_zero' K _

/-- **Young for the triad tensor**: 2Σ_r(Σ_p a_p S_p(r))² ≤ 2(Σw)²B. -/
theorem young_triad (P : Cone K) (a e w : I → R) (S : I → I → R) (l m : List I) (B : R)
    (hw : ∀ p, P.nn (w p)) (ha : ∀ p, a p = K.mul (e p) (w p)) (he : ∀ p, K.mul (e p) (e p) = K.one)
    (hS : ∀ p, Le K P (lsum K (fun r => K.mul (S p r) (S p r)) m) B) :
    Le K P (K.add (lsum K (fun r => K.mul (lsum K (fun p => K.mul (a p) (S p r)) l) (lsum K (fun p => K.mul (a p) (S p r)) l)) m)
                  (lsum K (fun r => K.mul (lsum K (fun p => K.mul (a p) (S p r)) l) (lsum K (fun p => K.mul (a p) (S p r)) l)) m))
      (K.add (K.mul (lsum K w l) (K.mul (lsum K w l) B)) (K.mul (lsum K w l) (K.mul (lsum K w l) B))) := by
  have per : ∀ r, Le K P
      (K.add (K.mul (lsum K (fun p => K.mul (a p) (S p r)) l) (lsum K (fun p => K.mul (a p) (S p r)) l))
        (K.mul (lsum K (fun p => K.mul (a p) (S p r)) l) (lsum K (fun p => K.mul (a p) (S p r)) l)))
      (K.add (K.mul (lsum K w l) (lsum K (fun p => K.mul (w p) (K.mul (S p r) (S p r))) l))
        (K.mul (lsum K w l) (lsum K (fun p => K.mul (w p) (K.mul (S p r) (S p r))) l))) := by
    intro r
    have e1 : lsum K (fun p => K.mul (a p) (S p r)) l = lsum K (fun p => K.mul (w p) (K.mul (e p) (S p r))) l :=
      lsum_ext K _ _ (fun p => by rw [ha p]; lib_ring) l
    have e2 : lsum K (fun p => K.mul (w p) (K.mul (K.mul (e p) (S p r)) (K.mul (e p) (S p r)))) l
        = lsum K (fun p => K.mul (w p) (K.mul (S p r) (S p r))) l :=
      lsum_ext K _ _ (fun p => by
        rw [show K.mul (K.mul (e p) (S p r)) (K.mul (e p) (S p r)) = K.mul (K.mul (e p) (e p)) (K.mul (S p r) (S p r))
          by lib_ring, he p, K.one_mul]) l
    have s : Le K P
        (K.add (K.mul (lsum K (fun p => K.mul (w p) (K.mul (e p) (S p r))) l) (lsum K (fun p => K.mul (w p) (K.mul (e p) (S p r))) l))
          (K.mul (lsum K (fun p => K.mul (w p) (K.mul (e p) (S p r))) l) (lsum K (fun p => K.mul (w p) (K.mul (e p) (S p r))) l)))
        (K.add (K.mul (lsum K w l) (lsum K (fun p => K.mul (w p) (K.mul (K.mul (e p) (S p r)) (K.mul (e p) (S p r)))) l))
          (K.mul (lsum K w l) (lsum K (fun p => K.mul (w p) (K.mul (K.mul (e p) (S p r)) (K.mul (e p) (S p r)))) l))) :=
      wcs2 K P w (fun p => K.mul (e p) (S p r)) l hw
    rw [← e1, e2] at s
    exact s
  have s1 := lsum_le K P _ _ per m
  rw [lsum_add, lsum_add, lsum_mul_left] at s1
  have sb := sum_bound K P w S l m B hw hS
  have wn : P.nn (lsum K w l) := lsum_nn K P w hw l
  have s2 := Riccati.le_mul_left K P _ _ _ wn sb
  exact le_trans' K P _ _ _ s1 (Riccati.le_add K P _ _ _ _ s2 s2)

/-- NlDivBound.T as Σ_p a_p S_p(r), a_p = (u_p)_j, S_p(r) = Σ_q δ_pqr (v_q)_i. -/
theorem T_eq (l : List I) (δ : I → I → I → R) (u v : I → V3 R) (r : I) (fi fj : V3 R → R) :
    NlDivBound.T K l δ u v r fi fj
      = lsum K (fun p => K.mul (fj (u p)) (lsum K (fun q => K.mul (δ p q r) (fi (v q))) l)) l := by
  show lsum K (fun p => lsum K (fun q => K.mul (δ p q r) (K.mul (fj (u p)) (fi (v q)))) l) l = _
  refine lsum_ext K _ _ (fun p => ?_) l
  rw [← lsum_mul_left K (fj (u p)) _ l]
  exact lsum_ext K _ _ (fun q => by lib_ring) l

end YoungTriad

#print axioms YoungTriad.sum_bound
#print axioms YoungTriad.young_triad
#print axioms YoungTriad.T_eq
