/-
  ym/HeatXtr — T45, G78m route (f), part 6e(p): the truncation extra of the even heat-product formula is at most the
  next outer moments times the window (0 ≤ Q):
    X_p(r) ≤ W₀(p) · Ax_p(r),   Ax_p(r) = Σ_{t<p} M_{r+1+t}² Q^{M_{r+1+t}²},  M_s = 2p+2+2s,
  since wgt(M, d) = (M² − d²) Q^{M²} Q^{d²} ≤ Q^{d²} · M² Q^{M²} and the inner sums have at most p terms.
  So X/A is a ratio of far to near outer Gaussian moments.  Lean 4 core only, no axioms.
-/
import ym.HeatRatioO
import lib.NatSub

namespace HeatXtr

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Ax (Q : R) (p r : Nat) : R :=
  QBinom.sumN K (fun t => K.mul (cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t))) (pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)))) p

theorem sumN_len (f : Nat → R) (hf : ∀ i, O.le K.zero (f i)) (a b : Nat) (h : a ≤ b) :
    O.le (QBinom.sumN K f a) (QBinom.sumN K f b) := by
  obtain ⟨c, hc⟩ := LibNatSub.le_ex h
  rw [hc, ThetaDup4.sumN_split K f a c]
  have h2 := O.add_le_add _ _ _ _ (O.le_refl (QBinom.sumN K f a)) (TripleE.sumN_nn K O _ (fun i => hf (a + i)) c)
  rw [DetChain.add_zero'] at h2
  exact h2

theorem wgt_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (M d : Nat) :
    O.le (wgt K Q M d) (K.mul (pwR K Q (d * d)) (K.mul (cN K (M * M)) (pwR K Q (M * M)))) := by
  rw [HeatFac.wgt_sep]
  have hb := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (d * d))
    (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ h1 (M * M)) (AreaLower.pw_nn K O Q hQ h1 (d * d)))
  have s := AltSum.sub_le K O (K.mul (cN K (M * M)) (K.mul (pwR K Q (M * M)) (pwR K Q (d * d)))) _ hb
  generalize cN K (M * M) = a at s ⊢
  generalize cN K (d * d) = b at s ⊢
  generalize pwR K Q (M * M) = x at s ⊢
  generalize pwR K Q (d * d) = y at s ⊢
  rw [show K.add (K.mul a (K.mul x y)) (K.neg (K.mul b (K.mul x y))) = K.mul (K.add a (K.neg b)) (K.mul x y) by lib_ring,
    show K.mul a (K.mul x y) = K.mul y (K.mul a x) by lib_ring] at s
  exact s

/-- **truncation extra ≤ window × far outer moments** -/
theorem Xtr_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (Xtr K Q p r) (K.mul (Ax K Q p r) (W0 K Q p)) := by
  show O.le (QBinom.sumN K _ (p + 1)) (K.mul _ (QBinom.sumN K _ (p + 1)))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (p + 1) (fun c hc => by
    show O.le (K.mul (mu K (2 * c)) (QBinom.sumN K (fun t => wgt K Q (Mt p (r + 1 + t)) (2 * c)) (p - c)))
      (K.mul (Ax K Q p r) (K.mul (mu K (2 * c)) (pwR K Q (2 * c * (2 * c)))))
    have s1 := TripleE.sumN_mono_lt K O (fun t => wgt K Q (Mt p (r + 1 + t)) (2 * c))
      (fun t => K.mul (pwR K Q (2 * c * (2 * c)))
        (K.mul (cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t))) (pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)))))
      (p - c) (fun t _ => wgt_le K O h1 Q hQ _ _)
    have hle : p - c ≤ p := Nat.le.intro (LibNatSub.sub_add (Nat.le_of_lt_succ hc))
    have s2 := sumN_len K O (fun t => K.mul (pwR K Q (2 * c * (2 * c)))
        (K.mul (cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t))) (pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)))))
      (fun t => O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ h1 _)
        (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _))) (p - c) p hle
    rw [QBinom.sumN_mul K (pwR K Q (2 * c * (2 * c))) _ p] at s2
    have s3 := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ s1 s2) (HeatLow.mu_nn K O h1 (2 * c))
    generalize QBinom.sumN K (fun t => wgt K Q (Mt p (r + 1 + t)) (2 * c)) (p - c) = S at s3 ⊢
    generalize mu K (2 * c) = m at s3 ⊢
    generalize pwR K Q (2 * c * (2 * c)) = x at s3 ⊢
    have eA : QBinom.sumN K (fun t => K.mul (cN K (Mt p (r + 1 + t) * Mt p (r + 1 + t)))
        (pwR K Q (Mt p (r + 1 + t) * Mt p (r + 1 + t)))) p = Ax K Q p r := rfl
    rw [eA] at s3
    generalize Ax K Q p r = A at s3 ⊢
    rw [show K.mul S m = K.mul m S by lib_ring, show K.mul (K.mul x A) m = K.mul A (K.mul m x) by lib_ring] at s3
    exact s3)

end HeatXtr

#print axioms HeatXtr.sumN_len
#print axioms HeatXtr.wgt_le
#print axioms HeatXtr.Xtr_le
