/-
  ym/HeatW0V0 — T45, G78m route (f), part 6e(m): the next even window is at most the odd one plus 1 (0 ≤ Q ≤ 1):
    W₀(p+1) ≤ V₀(p) + 1.
  W₀(p+1) − V₀(p) = T_{2p+2}(d ↦ Q^{d²}) = 1 − 2·A,  A = alternating tail ≥ 0 (ThetaDup3.altT_bnd).
  Lean 4 core only, no axioms.
-/
import ym.HeatV0W0

namespace HeatW0V0

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2 HeatOddB HeatWinTheta

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **next even window ≤ odd window + 1** -/
theorem W0_succ_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p : Nat) :
    O.le (W0 K Q (p + 1)) (K.add (V0 K Q p) K.one) := by
  have e1 := W0_sub_V0 K Q p
  have hW : W0 K Q (p + 1) = K.add (W0 K Q p) (K.mul (K.add K.one K.one) (gq K Q (2 * p + 1 + 1))) := by
    show K.add (W0 K Q p) (K.mul (mu K (2 * (p + 1))) (pwR K Q (2 * (p + 1) * (2 * (p + 1))))) = _
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat]
    rfl
  have hT : AltDiff.tS K (gq K Q) (2 * p + 1 + 1) = K.add (AltDiff.tS K (gq K Q) (2 * p + 1))
      (K.mul (K.add K.one K.one) (K.mul (AltDiff.sg K (2 * p + 1 + 1)) (gq K Q (2 * p + 1 + 1)))) := rfl
  have hs : AltDiff.sg K (2 * p + 1 + 1) = K.one := by
    rw [show 2 * p + 1 + 1 = 2 * (p + 1) by lib_nat]; exact ThetaDup.sg_two K (p + 1)
  rw [hs] at hT
  have sp := ThetaDup3.tS_split K (gq K Q) 0 (2 * p + 1 + 1)
  rw [show 0 + (2 * p + 1 + 1) = 2 * p + 1 + 1 by lib_nat] at sp
  have t0 : AltDiff.tS K (gq K Q) 0 = K.one := rfl
  have s1 : AltDiff.sg K (0 + 1) = K.neg K.one := rfl
  have tw : AltDiff.two K = K.add K.one K.one := rfl
  rw [t0, s1, tw] at sp
  have ha := (ThetaDup3.altT_bnd K O (gq K Q) (HeatV0W0.gq_dec K O h1 Q hQ0 hQ1)
    (fun c => AreaLower.pw_nn K O Q hQ0 h1 (c * c)) (2 * p + 1 + 1) 1).1
  rw [hW]
  generalize W0 K Q p = W at e1 ⊢
  generalize V0 K Q p = V at e1 ⊢
  generalize gq K Q (2 * p + 1 + 1) = g at hT ⊢
  generalize ThetaDup3.altT K (gq K Q) 1 (2 * p + 1 + 1) = a at sp ha
  generalize AltDiff.tS K (gq K Q) (2 * p + 1 + 1) = t2 at hT sp
  generalize AltDiff.tS K (gq K Q) (2 * p + 1) = t1 at e1 hT
  have eq : K.add W (K.mul (K.add K.one K.one) g)
      = K.add V (K.add (K.add W (K.neg V)) (K.mul (K.add K.one K.one) (K.mul K.one g))) := by lib_ring
  rw [eq, e1, ← hT, sp]
  have h2a := O.mul_nonneg _ _ (O.le_trans _ _ _ h1 (by
    have h := O.add_le_add _ _ _ _ (O.le_refl K.one) h1
    rw [DetChain.add_zero'] at h
    exact h)) ha
  have hsub := AltSum.sub_le K O K.one _ h2a
  rw [show K.add K.one (K.neg (K.mul (K.add K.one K.one) a))
    = K.add K.one (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) a)) by lib_ring] at hsub
  exact O.add_le_add _ _ _ _ (O.le_refl V) hsub

end HeatW0V0

#print axioms HeatW0V0.W0_succ_le
