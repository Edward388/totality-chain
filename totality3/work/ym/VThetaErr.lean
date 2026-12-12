/-
  ym/VThetaErr — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e3): weighted versus plain alternating window sums.
  The weighted full sums S_N(c_{N+d}(m² − d²)) are ≥ 0 exactly (FullLink.SN_full, MomAlpha.full_w); the plain sums
  (the theta parts ϑ₄, κ of a pair) differ from them only by the weight defects W − w_d of the central Gaussian binomials:
      wt_gap    0 ≤ [2N,N] − [2N,N+k] ≤ [2N,N]·Σ_{m=u+1}^{u+k} q^m          (N = k + u, 0 ≤ q < 1)
      prod_bd   0 ≤ a ≤ E, |x| ≤ H  ⇒  |a·x| ≤ E·H
      sm_err    W·S_σ(h) − S_σ(w·h) = −2·Alt_σ(d ↦ (W − w_{d+1})·h_{d+1})      (w_0 = W)
      alt_abs_lt  termwise bounds on the first n terms bound Alt_n
      sm_bnd    |W·S_σ(h) − S_σ(w·h)| ≤ 2·Σ_{d<σ} E_{d+1}·H_{d+1}  when 0 ≤ W − w_{d+1} ≤ E_{d+1}, |h_{d+1}| ≤ H_{d+1}
  Lean 4 core only, no axioms.
-/
import ym.AltAbs
import ym.QBinomBd
import ym.AltSplit
import ym.TripleA
import ym.R2aAbs

namespace VThetaErr

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem neg_le (a b : R) (h : O.le b a) : O.le (K.neg a) (K.neg b) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.neg a) (K.neg b)))
  rw [show K.add b (K.add (K.neg a) (K.neg b)) = K.neg a by lib_ring,
    show K.add a (K.add (K.neg a) (K.neg b)) = K.neg b by lib_ring] at this
  exact this

/-- **weight defect of the central Gaussian binomial**: 0 ≤ W − w ≤ W·sg, W = [2N,N], w = [2N,N+k], N = k + u -/
theorem wt_gap (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hne : q ≠ K.one) (k u : Nat) :
    O.le K.zero (K.add (QBinom.G K q (2 * (k + u)) (k + u)) (K.neg (QBinom.G K q (2 * (k + u)) (k + u + k))))
    ∧ O.le (K.add (QBinom.G K q (2 * (k + u)) (k + u)) (K.neg (QBinom.G K q (2 * (k + u)) (k + u + k))))
        (K.mul (QBinom.G K q (2 * (k + u)) (k + u)) (QBinomBd.sg K q u k)) := by
  refine ⟨AltSum.le_sub K O _ _ (QBinomBd.central_hi K O F h1 h10 q hq0 hq1 hne k u), ?_⟩
  have lo := QBinomBd.central_lo K O h1 q hq0 hq1 k u
  have we := QBinomBd.weier K O h1 q hq0 hq1 u k
  have W0 := QBinomBd.G_nn K O h1 q hq0 (2 * (k + u)) (k + u)
  have m := O.mul_le_mul_right _ _ _ we W0
  have c := O.le_trans _ _ _ m lo
  -- (1 − sg)·W ≤ w  ⇒  W − w ≤ W·sg
  have := O.add_le_add _ _ _ _ c (O.le_refl (K.add (K.mul (QBinom.G K q (2 * (k + u)) (k + u)) (QBinomBd.sg K q u k))
    (K.neg (QBinom.G K q (2 * (k + u)) (k + u + k)))))
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (R2aAbs.leq K O _ _ (by lib_ring)))

/-- |a·x| ≤ E·H for 0 ≤ a ≤ E, |x| ≤ H, 0 ≤ H -/
theorem prod_bd (a E x H : R) (ha : O.le K.zero a) (haE : O.le a E) (hxl : O.le (K.neg H) x) (hxu : O.le x H)
    (hH : O.le K.zero H) : O.le (K.neg (K.mul E H)) (K.mul a x) ∧ O.le (K.mul a x) (K.mul E H) := by
  have u1 := O.mul_le_mul_right _ _ a hxu ha
  have u2 := O.mul_le_mul_right _ _ H haE hH
  have aH : O.le (K.mul a x) (K.mul a H) :=
    O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm a x)) (O.le_trans _ _ _ u1 (R2aAbs.leq K O _ _ (K.mul_comm H a)))
  refine ⟨?_, O.le_trans _ _ _ aH u2⟩
  have l1 := O.mul_le_mul_right _ _ a hxl ha
  have l2 := neg_le K O _ _ u2
  exact O.le_trans _ _ _ l2 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
    (O.le_trans _ _ _ l1 (R2aAbs.leq K O _ _ (K.mul_comm x a))))

/-- one signed term: |x| ≤ a ⇒ |s_n·x| ≤ a -/
theorem sgn_term (n : Nat) (x a : R) (hl : O.le (K.neg a) x) (hu : O.le x a) :
    O.le (K.neg a) (K.mul (AltSplit.sgn K n) x) ∧ O.le (K.mul (AltSplit.sgn K n) x) a := by
  cases AltAbs.sgn_cases K n with
  | inl h => rw [h, K.one_mul]; exact ⟨hl, hu⟩
  | inr h =>
    rw [h]
    have l2 := neg_le K O _ _ hu
    have u2 := neg_le K O _ _ hl
    exact ⟨O.le_trans _ _ _ l2 (R2aAbs.leq K O _ _ (by lib_ring)),
      O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ u2 (R2aAbs.leq K O _ _ (by lib_ring)))⟩

/-- alternating sum bounded by termwise bounds, only the first n terms used -/
theorem alt_abs_lt (H a : Nat → R) : ∀ n, (∀ i, i < n → O.le (K.neg (a i)) (H i) ∧ O.le (H i) (a i)) →
    O.le (K.neg (sumN K a n)) (BooleAlt.alt K H n) ∧ O.le (BooleAlt.alt K H n) (sumN K a n)
  | 0, _ => by
    show O.le (K.neg K.zero) K.zero ∧ O.le K.zero K.zero
    exact ⟨R2aAbs.leq K O _ _ (by lib_ring), O.le_refl _⟩
  | n + 1, h => by
    have ih := alt_abs_lt H a n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have tb := sgn_term K O n (H n) (a n) hn.1 hn.2
    show O.le (K.neg (K.add (sumN K a n) (a n))) (K.add (BooleAlt.alt K H n) (K.mul (AltSplit.sgn K n) (H n)))
      ∧ O.le (K.add (BooleAlt.alt K H n) (K.mul (AltSplit.sgn K n) (H n))) (K.add (sumN K a n) (a n))
    exact ⟨O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ ih.1 tb.1),
      O.add_le_add _ _ _ _ ih.2 tb.2⟩

/-- the defect identity -/
theorem sm_err (W : R) (w h : Nat → R) (hw0 : w 0 = W) (σ : Nat) :
    K.add (K.mul W (AltSplit.Sm K h σ)) (K.neg (AltSplit.Sm K (fun d => K.mul (w d) (h d)) σ))
      = K.neg (K.mul (K.add K.one K.one)
          (BooleAlt.alt K (fun d => K.mul (K.add W (K.neg (w (d + 1)))) (h (d + 1))) σ)) := by
  show K.add (K.mul W (K.add (h 0) (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (h (d + 1))) σ))))
      (K.neg (K.add (K.mul (w 0) (h 0)) (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (w (d + 1)) (h (d + 1)))) σ))))
    = K.neg (K.mul (K.add K.one K.one)
        (sumN K (fun d => K.mul (AltSplit.sgn K d) (K.mul (K.add W (K.neg (w (d + 1)))) (h (d + 1)))) σ))
  rw [hw0]
  have e1 : sumN K (fun d => K.mul (AltSplit.sgn K d) (K.mul (K.add W (K.neg (w (d + 1)))) (h (d + 1)))) σ
      = K.neg (K.add (K.mul W (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (h (d + 1))) σ))
          (K.neg (sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (w (d + 1)) (h (d + 1)))) σ))) := by
    rw [← sumN_mul, TripleA.neg_sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (w (d + 1)) (h (d + 1)))),
      ← sumN_add, TripleA.neg_sumN]
    apply sumN_ext
    intro d
    try dsimp only
    rw [AltSplit.sgn_succ]
    generalize AltSplit.sgn K d = s; generalize w (d + 1) = a; generalize h (d + 1) = b
    lib_ring
  rw [e1]
  generalize sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (h (d + 1))) σ = S1
  generalize sumN K (fun d => K.mul (AltSplit.sgn K (d + 1)) (K.mul (w (d + 1)) (h (d + 1)))) σ = S2
  generalize h 0 = h0
  lib_ring

/-- **weighted versus plain window sum**: |W·S_σ(h) − S_σ(w·h)| ≤ 2·Σ_{d<σ} E_{d+1}·H_{d+1} -/
theorem sm_bnd (W : R) (w h E H : Nat → R) (hw0 : w 0 = W)
    (σ : Nat) (hwl : ∀ d, d < σ → O.le K.zero (K.add W (K.neg (w (d + 1)))))
    (hwu : ∀ d, d < σ → O.le (K.add W (K.neg (w (d + 1)))) (E (d + 1)))
    (hhl : ∀ d, d < σ → O.le (K.neg (H (d + 1))) (h (d + 1))) (hhu : ∀ d, d < σ → O.le (h (d + 1)) (H (d + 1)))
    (hH : ∀ d, d < σ → O.le K.zero (H (d + 1))) :
    O.le (K.neg (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (E (d + 1)) (H (d + 1))) σ)))
        (K.add (K.mul W (AltSplit.Sm K h σ)) (K.neg (AltSplit.Sm K (fun d => K.mul (w d) (h d)) σ)))
    ∧ O.le (K.add (K.mul W (AltSplit.Sm K h σ)) (K.neg (AltSplit.Sm K (fun d => K.mul (w d) (h d)) σ)))
        (K.mul (K.add K.one K.one) (sumN K (fun d => K.mul (E (d + 1)) (H (d + 1))) σ)) := by
  rw [sm_err K W w h hw0 σ]
  have ab := alt_abs_lt K O (fun d => K.mul (K.add W (K.neg (w (d + 1)))) (h (d + 1)))
    (fun d => K.mul (E (d + 1)) (H (d + 1))) σ
    (fun d hd => prod_bd K O _ _ _ _ (hwl d hd) (hwu d hd) (hhl d hd) (hhu d hd) (hH d hd))
  obtain ⟨l, u⟩ := ab
  have two := O.add_le_add _ _ _ _ u u
  have two' := O.add_le_add _ _ _ _ l l
  constructor
  · exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
      (O.le_trans _ _ _ (neg_le K O _ _ two) (R2aAbs.leq K O _ _ (by lib_ring)))
  · exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring))
      (O.le_trans _ _ _ (neg_le K O _ _ two') (R2aAbs.leq K O _ _ (by lib_ring)))

end VThetaErr

#print axioms VThetaErr.neg_le
#print axioms VThetaErr.wt_gap
#print axioms VThetaErr.prod_bd
#print axioms VThetaErr.sgn_term
#print axioms VThetaErr.alt_abs_lt
#print axioms VThetaErr.sm_err
#print axioms VThetaErr.sm_bnd
