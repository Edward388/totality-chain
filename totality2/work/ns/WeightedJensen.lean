/-
  ns/WeightedJensen.lean — T37 cycle 108: weighted Cauchy–Schwarz without square roots.

  Lean 4 core plus NSChain (lsum, Cone, Le) and lib/RingTac. For weights a ≥ 0 and values X on a list l:
      Σ_p Σ_q a_p a_q (X_p − X_q)² + 2(ΣaX)² = 2(Σa)(ΣaX²)                     double_identity
      (ΣaX)² ≤ (Σa)(ΣaX²)            (in rings where 2x = 0 ⇒ x = 0 fails, stated doubled)   wcs2
  This is the step that turns a per-p bound X_p² ≤ BC into (Σ_p a_p X_p)² ≤ (Σa)² BC: the discrete
  Young inequality Σ_{p+q+r=0} a_p b_q c_r ≤ ‖a‖₁‖b‖₂‖c‖₂ for the triad sums of a truncation.
-/
import NSChain
import lib.RingTac

namespace WeightedJensen
open DetChain NSChain LibRing

variable {R : Type} (K : CRing R) {I : Type}

theorem lsum_lsum (f g : I → R) (l m : List I) :
    lsum K (fun p => lsum K (fun q => K.mul (f p) (g q)) m) l = K.mul (lsum K f l) (lsum K g m) := by
  have e : ∀ p, lsum K (fun q => K.mul (f p) (g q)) m = K.mul (f p) (lsum K g m) :=
    fun p => lsum_mul_left K (f p) g m
  rw [lsum_ext K _ _ e l]
  induction l with
  | nil => show K.zero = K.mul K.zero _; lib_ring
  | cons x l ih =>
    show K.add (K.mul (f x) (lsum K g m)) (lsum K (fun p => K.mul (f p) (lsum K g m)) l)
      = K.mul (K.add (f x) (lsum K f l)) (lsum K g m)
    rw [ih]; lib_ring

theorem double_identity (a X : I → R) (l : List I) :
    K.add (lsum K (fun p => lsum K (fun q => K.mul (K.mul (a p) (a q))
        (K.mul (sub K (X p) (X q)) (sub K (X p) (X q)))) l) l)
      (K.add (K.mul (lsum K (fun p => K.mul (a p) (X p)) l) (lsum K (fun p => K.mul (a p) (X p)) l))
             (K.mul (lsum K (fun p => K.mul (a p) (X p)) l) (lsum K (fun p => K.mul (a p) (X p)) l)))
      = K.add (K.mul (lsum K a l) (lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l))
              (K.mul (lsum K a l) (lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l)) := by
  -- expand the inner term into three product sums
  have e : ∀ p q, K.mul (K.mul (a p) (a q)) (K.mul (sub K (X p) (X q)) (sub K (X p) (X q)))
      = K.add (K.add (K.mul (K.mul (a p) (K.mul (X p) (X p))) (a q)) (K.mul (a p) (K.mul (a q) (K.mul (X q) (X q)))))
          (K.neg (K.add (K.mul (K.mul (a p) (X p)) (K.mul (a q) (X q))) (K.mul (K.mul (a p) (X p)) (K.mul (a q) (X q))))) := by
    intro p q; lib_ring
  have inner : ∀ p, lsum K (fun q => K.mul (K.mul (a p) (a q)) (K.mul (sub K (X p) (X q)) (sub K (X p) (X q)))) l
      = K.add (K.add (lsum K (fun q => K.mul (K.mul (a p) (K.mul (X p) (X p))) (a q)) l)
                     (lsum K (fun q => K.mul (a p) (K.mul (a q) (K.mul (X q) (X q)))) l))
          (K.neg (K.add (lsum K (fun q => K.mul (K.mul (a p) (X p)) (K.mul (a q) (X q))) l)
                        (lsum K (fun q => K.mul (K.mul (a p) (X p)) (K.mul (a q) (X q))) l))) := by
    intro p
    rw [lsum_ext K _ _ (e p) l, lsum_add, lsum_add, lsum_neg, lsum_add]
  rw [lsum_ext K _ _ inner l, lsum_add, lsum_add, lsum_neg, lsum_add,
    lsum_lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) a l l,
    lsum_lsum K a (fun q => K.mul (a q) (K.mul (X q) (X q))) l l,
    lsum_lsum K (fun p => K.mul (a p) (X p)) (fun q => K.mul (a q) (X q)) l l]
  generalize lsum K a l = A
  generalize lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l = B
  generalize lsum K (fun p => K.mul (a p) (X p)) l = C
  lib_ring

/-- **Weighted Cauchy–Schwarz, doubled**: 2(ΣaX)² ≤ 2(Σa)(ΣaX²) for a ≥ 0. -/
theorem wcs2 (P : Cone K) (a X : I → R) (l : List I) (ha : ∀ p, P.nn (a p)) :
    Le K P (K.add (K.mul (lsum K (fun p => K.mul (a p) (X p)) l) (lsum K (fun p => K.mul (a p) (X p)) l))
                  (K.mul (lsum K (fun p => K.mul (a p) (X p)) l) (lsum K (fun p => K.mul (a p) (X p)) l)))
      (K.add (K.mul (lsum K a l) (lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l))
             (K.mul (lsum K a l) (lsum K (fun p => K.mul (a p) (K.mul (X p) (X p))) l))) := by
  have nn : ∀ m : List I, ∀ f : I → R, (∀ p, P.nn (f p)) → P.nn (lsum K f m) := by
    intro m f hf; induction m with
    | nil => exact P.nn_zero
    | cons x m ih => exact P.nn_add _ _ (hf x) ih
  refine ⟨_, nn l _ (fun p => nn l _ (fun q => P.nn_mul _ _ (P.nn_mul _ _ (ha p) (ha q)) (P.nn_sq (sub K (X p) (X q))))), ?_⟩
  rw [K.add_comm]; exact double_identity K a X l

end WeightedJensen

#print axioms WeightedJensen.lsum_lsum
#print axioms WeightedJensen.double_identity
#print axioms WeightedJensen.wcs2
