/-
  ns/DiscreteYoung.lean — T37 cycle 109: the discrete Young inequality for triad sums of a truncation.

  Lean 4 core plus ns/SumCS (cs_sum), ns/WeightedJensen (wcs2), ns/TriadSum (lsum_le, lsum_nn),
  ns/Riccati (le_mul_left), lib/RingTac. For the modes l, weights a ≥ 0, and for every p a map σ_p (the
  third mode of the triad (p, q, σ_p q)) whose shifted squares are bounded, Σ_q c(σ_p q)² ≤ C:
      2 (Σ_p a_p Σ_q b_q c(σ_p q))² ≤ 2 (Σ a)² · (Σ b²) · C
  i.e. |Σ_{p+q+r=0} a_p b_q c_r| ≤ ‖a‖₁ ‖b‖₂ ‖c‖₂ (C = ‖c‖₂² when σ_p is injective on the truncation).
-/
import ns.SumCS
import ns.WeightedJensen
import ns.TriadSum

namespace DiscreteYoung
open DetChain NSChain LibRing SumCS TriadSum

variable {R : Type} (K : CRing R) {I : Type}

theorem young (P : Cone K) (a b : I → R) (c : I → R) (σ : I → I → I) (l : List I) (C : R)
    (ha : ∀ p, P.nn (a p)) (hC : ∀ p, Le K P (lsum K (fun q => sq K (c (σ p q))) l) C) :
    Le K P (K.add (sq K (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (b q) (c (σ p q))) l)) l))
                  (sq K (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (b q) (c (σ p q))) l)) l)))
      (K.add (K.mul (K.mul (lsum K a l) (lsum K a l)) (K.mul (lsum K (fun q => sq K (b q)) l) C))
             (K.mul (K.mul (lsum K a l) (lsum K a l)) (K.mul (lsum K (fun q => sq K (b q)) l) C))) := by
  let X : I → R := fun p => lsum K (fun q => K.mul (b q) (c (σ p q))) l
  -- inner: X_p² ≤ (Σb²) C
  have bn : P.nn (lsum K (fun q => sq K (b q)) l) := lsum_nn K P _ (fun q => P.nn_sq _) l
  have inner : ∀ p, Le K P (K.mul (X p) (X p)) (K.mul (lsum K (fun q => sq K (b q)) l) C) := fun p =>
    le_trans' K P _ _ _ (cs_sum K P b (fun q => c (σ p q)) l) (Riccati.le_mul_left K P _ _ _ bn (hC p))
  -- outer: 2(ΣaX)² ≤ 2(Σa)(ΣaX²) ≤ 2(Σa)(Σa)(Σb²)C
  have w := WeightedJensen.wcs2 K P a X l ha
  have s2 : Le K P (lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l)
      (K.mul (lsum K a l) (K.mul (lsum K (fun q => sq K (b q)) l) C)) := by
    refine le_trans' K P _ _ _ (lsum_le K P _ (fun p => K.mul (a p) (K.mul (lsum K (fun q => sq K (b q)) l) C))
      (fun p => Riccati.le_mul_left K P _ _ _ (ha p) (inner p)) l) ⟨K.zero, P.nn_zero, ?_⟩
    rw [show K.add (lsum K (fun p => K.mul (a p) (K.mul (lsum K (fun q => sq K (b q)) l) C)) l) K.zero
        = lsum K (fun p => K.mul (a p) (K.mul (lsum K (fun q => sq K (b q)) l) C)) l by lib_ring]
    generalize K.mul (lsum K (fun q => sq K (b q)) l) C = BC
    rw [lsum_ext K _ (fun p => K.mul BC (a p)) (fun p => K.mul_comm _ _) l, lsum_mul_left, K.mul_comm]
  have an : P.nn (lsum K a l) := lsum_nn K P a ha l
  have m := Riccati.le_mul_left K P _ _ _ an s2
  refine le_trans' K P _ _ _ w (Riccati.le_add K P _ _ _ _ ?_ ?_) <;>
  · refine le_trans' K P _ _ _ m ⟨K.zero, P.nn_zero, by lib_ring⟩

end DiscreteYoung

#print axioms DiscreteYoung.young
