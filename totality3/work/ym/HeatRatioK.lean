/-
  ym/HeatRatioK — T45, G78m route (f), part 6e(l): an explicit D for HeatRatio. If 2·4·Q^{8(k+1)} ≤ 1 then
    Tl(k, J) ≤ 2 (2k+2)²   (HeatW2T.Tl_geo),
  and D = (2p+2)²W₀ − (2k)²W₀ − 2 Q^{(2k+2)²} · 2(2k+2)² satisfies D + (2k)²W₀ + E ≤ (2p+2)²W₀, so (p = k+J, L = 2p+2+r)
    (4q²c_{2p+1}) · D ≤ (2p+3)² Q^{4p+5} (W₀ + 1) · (4q²c_{2p}) + X′ · D   whenever D ≥ 0.
  Lean 4 core only, no axioms.
-/
import ym.HeatRatio

namespace HeatRatioK

open YMChain LinkIntegral SU2Char HeatPair CgSplit HeatR HeatFac2 HeatOddB MigdalCone HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem Tl_nn (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat) : O.le K.zero (Tl K Q k J) :=
  TripleE.sumN_nn K O _ (fun _ => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)) J

/-- **the tail sum is at most twice its first term once the ratio is ≤ 1/2** -/
theorem Tl_two (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat)
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))) K.one) :
    O.le (Tl K Q k J) (K.mul (two K) (cN K (2 * (k + 1) * (2 * (k + 1))))) := by
  have g := HeatW2T.Tl_geo K O h1 Q hQ0 k J
  have hT := Tl_nn K O h1 Q hQ0 k J
  have g2 := O.mul_le_mul_right _ _ _ g (two_nn K O h1)
  have hr := O.mul_le_mul_right _ _ _ hρ hT
  have tw : two K = K.add K.one K.one := rfl
  rw [tw] at g2 hr ⊢
  generalize Tl K Q k J = T at g g2 hr hT ⊢
  generalize K.mul (cN K 4) (pwR K Q (8 * (k + 1))) = ρ at g g2 hr
  generalize cN K (2 * (k + 1) * (2 * (k + 1))) = c at g g2 ⊢
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ g2 hr)
    (O.le_refl (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)))
  rw [show K.add (K.add (K.mul T (K.add K.one K.one)) (K.mul (K.mul (K.add K.one K.one) ρ) T))
        (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)) = T by lib_ring,
    show K.add (K.add (K.mul (K.add c (K.mul ρ T)) (K.add K.one K.one)) (K.mul K.one T))
        (K.add (K.neg (K.mul (K.mul (K.add K.one K.one) ρ) T)) (K.neg T)) = K.mul (K.add K.one K.one) c by lib_ring] at s
  exact s

/-- the explicit D -/
def Dk (Q : R) (k J : Nat) : R :=
  K.add (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J)))
    (K.neg (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
      (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (K.mul (two K) (cN K (2 * (k + 1) * (2 * (k + 1)))))))))

theorem Dk_ok (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (k J : Nat)
    (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))) K.one) :
    O.le (K.add (Dk K Q k J) (K.add (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)))
        (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))
      (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J))) := by
  have ht := Tl_two K O h1 Q hQ0 k J hρ
  have hq := O.mul_nonneg _ _ (two_nn K O h1) (AreaLower.pw_nn K O Q hQ0 h1 (2 * (k + 1) * (2 * (k + 1))))
  have s := O.mul_le_mul_right _ _ _ ht hq
  unfold Dk
  generalize Tl K Q k J = T at s ⊢
  generalize two K = t at s hq ⊢
  generalize pwR K Q (2 * (k + 1) * (2 * (k + 1))) = q at s hq ⊢
  generalize cN K (2 * (k + 1) * (2 * (k + 1))) = c at s ⊢
  generalize K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (W0 K Q (k + J)) = MW
  generalize K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J)) = NW
  have s2 := O.add_le_add _ _ _ _ s (O.le_refl (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c))))))
  rw [show K.add (K.mul T (K.mul t q)) (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c)))))
        = K.add (K.add MW (K.neg (K.add NW (K.mul t (K.mul q (K.mul t c)))))) (K.add NW (K.mul t (K.mul q T))) by lib_ring,
    show K.add (K.mul (K.mul t c) (K.mul t q)) (K.add MW (K.neg (K.mul t (K.mul q (K.mul t c))))) = MW by lib_ring] at s2
  exact s2

/-- **neighbour ratio with the explicit D** -/
theorem cgc_ratioK (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (k J r : Nat) (hρ : O.le (K.mul (two K) (K.mul (cN K 4) (pwR K Q (8 * (k + 1))))) K.one)
    (hD0 : O.le K.zero (Dk K Q k J)) :
    O.le (K.mul (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J) + 1))
          (pwR K (K.mul Q Q) 2))) (Dk K Q k J))
      (K.add (K.mul (K.mul (K.mul (cN K ((2 * (k + J) + 3) * (2 * (k + J) + 3))) (pwR K Q (4 * (k + J) + 5)))
            (K.add (W0 K Q (k + J)) K.one))
          (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J + 1) + r)) (hl K Q (2 * (k + J + 1) + r)) (2 * (k + J)))
            (pwR K (K.mul Q Q) 2))))
        (K.mul (Xo K Q (k + J) r) (Dk K Q k J))) :=
  HeatRatio.cgc_ratio K O h1 h10 Q hQ hQ1 k J r (Dk K Q k J) hD0 (Dk_ok K O h1 Q hQ k J hρ)

end HeatRatioK

#print axioms HeatRatioK.Tl_nn
#print axioms HeatRatioK.Tl_two
#print axioms HeatRatioK.Dk_ok
#print axioms HeatRatioK.cgc_ratioK
