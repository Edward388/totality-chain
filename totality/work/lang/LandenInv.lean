/-
  lang/LandenInv — LGL Shimura step E10 (inverting the Landen step). Let λ' = 4μ/(1 + μ)^2 (lang/LegendreLanden),
  (1 + μ)^2 w = 1, and κ with κ (1 + μ) = 1 − μ (κ = (1 − μ)/(1 + μ)). Then
      μ (1 + κ) = 1 − κ                                                                            (inv_mu)
      κ^2 = (1 − μ)^2 w = 1 − λ'                                                                   (inv_sq, inv_comp)
  so κ is a square root of the complementary modulus 1 − λ' (lang/LandenAGM) and μ = (1 − κ)/(1 + κ): the parameter λ
  = μ^2 is recovered from λ' and a choice of √(1 − λ'), i.e. the Landen step is invertible on the double cover.
    inv_mu, inv_sq, inv_comp
  Lean 4 core plus lang/LandenAGM; proofs by hand (lib_ring), no axioms.
-/
import lang.LandenAGM

namespace LandenInv

open DetChain LibRing LandenAGM

section
variable {R : Type} (K : CRing R)

/-- **μ (1 + κ) = 1 − κ.** -/
theorem inv_mu (m k : R) (hk : (K.mul k (K.add K.one m)) = K.add K.one (K.neg m)) :
    K.mul m (K.add K.one k) = K.add K.one (K.neg k) := by
  have e : K.mul m (K.add K.one k) = K.add (K.add K.one (K.neg k)) (K.add (K.mul k (K.add K.one m)) (K.neg (K.add K.one (K.neg m)))) := by
    lib_ring
  rw [e, hk]
  lib_ring

/-- **κ^2 = (1 − μ)^2 w.** -/
theorem inv_sq (m k w : R) (hk : (K.mul k (K.add K.one m)) = K.add K.one (K.neg m)) (hw : K.mul (K.mul (K.add K.one m) (K.add K.one m)) w = K.one) :
    K.mul k k = K.mul (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m))) w := by
  have e1 : K.mul k k = K.mul (K.mul k k) (K.mul (K.mul (K.add K.one m) (K.add K.one m)) w) := by
    rw [hw]
    lib_ring
  have e2 : K.mul (K.mul k k) (K.mul (K.mul (K.add K.one m) (K.add K.one m)) w) = K.mul (K.mul (K.mul k (K.add K.one m)) (K.mul k (K.add K.one m))) w := by lib_ring
  rw [e1, e2, hk]

/-- **κ^2 = 1 − λ'.** -/
theorem inv_comp (m k w : R) (hk : (K.mul k (K.add K.one m)) = K.add K.one (K.neg m)) (hw : K.mul (K.mul (K.add K.one m) (K.add K.one m)) w = K.one) :
    K.mul k k = K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w))) := by
  rw [inv_sq K m k w hk hw, landen_comp K m w hw]

end

end LandenInv

#print axioms LandenInv.inv_mu
#print axioms LandenInv.inv_sq
#print axioms LandenInv.inv_comp
