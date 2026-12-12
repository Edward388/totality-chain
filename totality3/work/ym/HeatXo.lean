/-
  ym/HeatXo — T45, G78m route (f), part 6e(q): the odd truncation extra is at most the odd window times the next odd
  outer moments (0 ≤ Q):
    X′_p(r) ≤ V₀(p) · Axo_p(r),   Axo_p(r) = Σ_{t<p} M_t′² Q^{M_t′²},  M_t′ = 2p+3+2(r+1+t).
  Odd counterpart of HeatXtr.  Lean 4 core only, no axioms.
-/
import ym.HeatXtr

namespace HeatXo

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatXtr

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Axo (Q : R) (p r : Nat) : R :=
  QBinom.sumN K (fun t => K.mul (cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))
    (pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))) p

/-- **odd truncation extra ≤ odd window × far outer moments** -/
theorem Xo_le (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (Xo K Q p r) (K.mul (Axo K Q p r) (V0 K Q p)) := by
  show O.le (QBinom.sumN K _ (p + 1)) (K.mul _ (QBinom.sumN K _ (p + 1)))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ (p + 1) (fun c hc => by
    show O.le (K.mul (mu K (2 * c + 1)) (QBinom.sumN K (fun t => wgt K Q ((2 * p + 3 + 2 * (r + 1 + t))) (2 * c + 1)) (p - c)))
      (K.mul (Axo K Q p r) (K.mul (mu K (2 * c + 1)) (pwR K Q ((2 * c + 1) * (2 * c + 1)))))
    have s1 := TripleE.sumN_mono_lt K O (fun t => wgt K Q ((2 * p + 3 + 2 * (r + 1 + t))) (2 * c + 1))
      (fun t => K.mul (pwR K Q ((2 * c + 1) * (2 * c + 1)))
        (K.mul (cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t)))) (pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))))
      (p - c) (fun t _ => wgt_le K O h1 Q hQ _ _)
    have hle : p - c ≤ p := Nat.le.intro (LibNatSub.sub_add (Nat.le_of_lt_succ hc))
    have s2 := sumN_len K O (fun t => K.mul (pwR K Q ((2 * c + 1) * (2 * c + 1)))
        (K.mul (cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t)))) (pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))))
      (fun t => O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ h1 _)
        (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _))) (p - c) p hle
    rw [QBinom.sumN_mul K (pwR K Q ((2 * c + 1) * (2 * c + 1))) _ p] at s2
    have s3 := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ s1 s2) (HeatLow.mu_nn K O h1 (2 * c + 1))
    generalize QBinom.sumN K (fun t => wgt K Q ((2 * p + 3 + 2 * (r + 1 + t))) (2 * c + 1)) (p - c) = S at s3 ⊢
    generalize mu K (2 * c + 1) = m at s3 ⊢
    generalize pwR K Q ((2 * c + 1) * (2 * c + 1)) = x at s3 ⊢
    have eA : QBinom.sumN K (fun t => K.mul (cN K ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))
        (pwR K Q ((2 * p + 3 + 2 * (r + 1 + t)) * (2 * p + 3 + 2 * (r + 1 + t))))) p = Axo K Q p r := rfl
    rw [eA] at s3
    generalize Axo K Q p r = A at s3 ⊢
    rw [show K.mul S m = K.mul m S by lib_ring, show K.mul (K.mul x A) m = K.mul A (K.mul m x) by lib_ring] at s3
    exact s3)

end HeatXo

#print axioms HeatXo.Xo_le
