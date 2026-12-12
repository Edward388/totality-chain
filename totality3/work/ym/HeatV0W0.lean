/-
  ym/HeatV0W0 — T45, G78m route (f), part 6e(h): the odd parity window is at most the even one plus 1 (0 ≤ Q ≤ 1):
    V₀(p) ≤ W₀(p) + 1.
  W₀ − V₀ = T_{2p+1}(d ↦ Q^{d²}) (HeatWinTheta) = 1 − 2·A,  A = Q^1 − Q^4 + Q^9 − … (alternating tail, 0 ≤ A ≤ Q ≤ 1,
  ThetaDup3.altT_bnd).  (V₀ ≤ W₀ itself fails near Q = 1, where W₀ − V₀ → −1.)  Lean 4 core only, no axioms.
-/
import ym.HeatW2

namespace HeatV0W0

open YMChain LinkIntegral SU2Char MigdalCone HeatFac2 HeatOddB HeatWinTheta

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem gq_dec (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (c : Nat) :
    O.le (gq K Q (c + 1)) (gq K Q c) :=
  ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c))

/-- **odd window ≤ even window + 1** -/
theorem V0_le (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (p : Nat) :
    O.le (V0 K Q p) (K.add (W0 K Q p) K.one) := by
  have e := W0_sub_V0 K Q p
  have sp := ThetaDup3.tS_split K (gq K Q) 0 (2 * p + 1)
  rw [show 0 + (2 * p + 1) = 2 * p + 1 by lib_nat] at sp
  rw [sp] at e
  have hb := (ThetaDup3.altT_bnd K O (gq K Q) (gq_dec K O h1 Q hQ0 hQ1)
    (fun c => AreaLower.pw_nn K O Q hQ0 h1 (c * c)) (2 * p + 1) 1).2
  have hq1 : O.le (gq K Q 1) K.one := ConeBound.pw_anti K O h1 Q hQ0 hQ1 1 0 (Nat.zero_le 1)
  have ha := O.le_trans _ _ _ hb hq1
  have h2 := O.add_le_add _ _ _ _ ha ha
  have t0 : AltDiff.tS K (gq K Q) 0 = K.one := rfl
  have s1 : AltDiff.sg K (0 + 1) = K.neg K.one := rfl
  have tw : AltDiff.two K = K.add K.one K.one := rfl
  rw [t0, s1, tw] at e
  generalize W0 K Q p = W at e ⊢
  generalize V0 K Q p = V at e ⊢
  generalize ThetaDup3.altT K (gq K Q) 1 (2 * p + 1) = a at e h2
  have eV : V = K.add W (K.neg (K.add W (K.neg V))) := by lib_ring
  rw [e] at eV
  rw [eV]
  have h3 := O.add_le_add _ _ _ _ (O.le_refl (K.add W (K.neg K.one))) h2
  rw [show K.add (K.add W (K.neg K.one)) (K.add a a)
      = K.add W (K.neg (K.add K.one (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) a)))) by lib_ring,
    show K.add (K.add W (K.neg K.one)) (K.add K.one K.one) = K.add W K.one by lib_ring] at h3
  exact h3

end HeatV0W0

#print axioms HeatV0W0.gq_dec
#print axioms HeatV0W0.V0_le
