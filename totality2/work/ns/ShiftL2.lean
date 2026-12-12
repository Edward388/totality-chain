/-
  ns/ShiftL2.lean — T37 G795-P, lemma P5b-ii (second part): the triad shift is an ℓ²-contraction. For a triad
  indicator δ ∈ {0, 1} with the sparsity of Fourier modes (TriadSparse.spA, spB: for fixed p at most one q per r and
  at most one r per q), the shifted sequence S_p(r) = Σ_q δ_pqr b_q satisfies
      Σ_r S_p(r)² ≤ Σ_q b_q²,
  the hypothesis hS of YoungTriad.young_triad with B = ‖b‖₂². Together:
      t_l2   2 Σ_r (Σ_p a_p S_p(r))² ≤ 2 (Σ w)² Σ_q b_q²    (a = e·w, e² = 1, w ≥ 0)
  i.e. ‖T_r‖-sums of NlDivBound are bounded by ‖u‖₁²‖v‖₂², truncation-uniformly.
    shift_mode  S_p(r)² ≤ Σ_q δ_pqr b_q²
    shift_l2    the contraction
    t_l2        combined with YoungTriad

  Lean 4 core plus ns/TriadLinf (wcs), ns/ForceSob (le_mul_right'), ns/YoungTriad. Proofs by hand.
-/
import ns.TriadLinf
import ns.ForceSob
import ns.YoungTriad

namespace ShiftL2
open DetChain NSChain LibRing TriadSum

variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem shift_mode (δ : I → I → I → R) (b : I → R) (l : List I) (p r : I)
    (h01 : ∀ q, δ p q r = K.zero ∨ δ p q r = K.one) (spA : Le K P (lsum K (fun q => δ p q r) l) K.one) :
    Le K P (K.mul (lsum K (fun q => K.mul (δ p q r) (b q)) l) (lsum K (fun q => K.mul (δ p q r) (b q)) l))
      (lsum K (fun q => K.mul (δ p q r) (K.mul (b q) (b q))) l) := by
  have hδn : ∀ q, P.nn (δ p q r) := fun q => by
    cases h01 q with
    | inl h => rw [h]; exact P.nn_zero
    | inr h => rw [h]; exact one_nn K P
  have c : Le K P (K.mul (lsum K (fun q => K.mul (δ p q r) (b q)) l) (lsum K (fun q => K.mul (δ p q r) (b q)) l))
      (K.mul (lsum K (fun q => δ p q r) l) (lsum K (fun q => K.mul (δ p q r) (K.mul (b q) (b q))) l)) :=
    TriadLinf.wcs K P (fun q => δ p q r) b hδn l
  have Xn : P.nn (lsum K (fun q => K.mul (δ p q r) (K.mul (b q) (b q))) l) :=
    lsum_nn K P _ (fun q => P.nn_mul _ _ (hδn q) (P.nn_sq _)) l
  have m := ForceSob.le_mul_right' K P spA Xn
  rw [K.one_mul] at m
  exact le_trans' K P _ _ _ c m

/-- **The triad shift is an ℓ²-contraction.** -/
theorem shift_l2 (δ : I → I → I → R) (b : I → R) (l : List I) (p : I)
    (h01 : ∀ q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (spA : ∀ r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ q, Le K P (lsum K (fun r => δ p q r) l) K.one) :
    Le K P (lsum K (fun r => K.mul (lsum K (fun q => K.mul (δ p q r) (b q)) l) (lsum K (fun q => K.mul (δ p q r) (b q)) l)) l)
      (lsum K (fun q => K.mul (b q) (b q)) l) := by
  have s1 := lsum_le K P _ _ (fun r => shift_mode K P δ b l p r (fun q => h01 q r) (spA r)) l
  refine le_trans' K P _ _ _ s1 ?_
  rw [show lsum K (fun r => lsum K (fun q => K.mul (δ p q r) (K.mul (b q) (b q))) l) l
      = lsum K (fun q => lsum K (fun r => K.mul (δ p q r) (K.mul (b q) (b q))) l) l
      from (FourierGalerkin.lsum_swap K (fun q r => K.mul (δ p q r) (K.mul (b q) (b q))) l l).symm]
  rw [lsum_ext K _ (fun q => K.mul (K.mul (b q) (b q)) (lsum K (fun r => δ p q r) l)) (fun q => by
    rw [← lsum_mul_left K (K.mul (b q) (b q)) _ l]
    exact lsum_ext K _ _ (fun r => K.mul_comm _ _) l) l]
  refine le_trans' K P _ _ _ (lsum_le K P _ (fun q => K.mul (K.mul (b q) (b q)) K.one)
    (fun q => Riccati.le_mul_left K P _ _ _ (P.nn_sq _) (spB q)) l) ⟨K.zero, P.nn_zero, ?_⟩
  rw [add_zero']
  exact lsum_ext K _ _ (fun q => mul_one' K _) l

/-- **‖a ∗ b‖₂² ≤ ‖a‖₁²‖b‖₂² on triads** (doubled). -/
theorem t_l2 (δ : I → I → I → R) (a e w b : I → R) (l : List I)
    (h01 : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one)
    (spA : ∀ p r, Le K P (lsum K (fun q => δ p q r) l) K.one) (spB : ∀ p q, Le K P (lsum K (fun r => δ p q r) l) K.one)
    (hw : ∀ p, P.nn (w p)) (ha : ∀ p, a p = K.mul (e p) (w p)) (he : ∀ p, K.mul (e p) (e p) = K.one) :
    Le K P (K.add (lsum K (fun r => K.mul (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (δ p q r) (b q)) l)) l)
          (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (δ p q r) (b q)) l)) l)) l)
        (lsum K (fun r => K.mul (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (δ p q r) (b q)) l)) l)
          (lsum K (fun p => K.mul (a p) (lsum K (fun q => K.mul (δ p q r) (b q)) l)) l)) l))
      (K.add (K.mul (lsum K w l) (K.mul (lsum K w l) (lsum K (fun q => K.mul (b q) (b q)) l)))
        (K.mul (lsum K w l) (K.mul (lsum K w l) (lsum K (fun q => K.mul (b q) (b q)) l)))) :=
  YoungTriad.young_triad K P a e w (fun p r => lsum K (fun q => K.mul (δ p q r) (b q)) l) l l _ hw ha he
    (fun p => shift_l2 K P δ b l p (fun q r => h01 p q r) (spA p) (spB p))

end ShiftL2

#print axioms ShiftL2.shift_mode
#print axioms ShiftL2.shift_l2
#print axioms ShiftL2.t_l2
