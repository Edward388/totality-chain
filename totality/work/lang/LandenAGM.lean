/-
  lang/LandenAGM — LGL Shimura step E10 (the Landen step is the arithmetic–geometric mean step). For a, b with
  (a + b)^2 v = 1, the Landen parameter of lang/LegendreLanden in homogeneous form is λ' = 4ab/(a + b)^2, and
      1 − 4 a b v = (a − b)^2 v                                                                    (agm_comp)
  i.e. the complementary modulus 1 − λ' = ((a − b)/(a + b))^2; with μ = b/a (a ai = 1) and w = a^2 v,
      (1 + μ)^2 w = 1,   4 μ w = 4 a b v                                                           (agm_w, agm_lam)
  so λ' = (√(ab) / ((a + b)/2))^2: one Landen step replaces (a, b) by the arithmetic and geometric means, as in Gauss's
  AGM; the special case a = 1 gives 1 − 4μ/(1 + μ)^2 = ((1 − μ)/(1 + μ))^2                     (landen_comp)
    agm_comp, agm_w, agm_lam, landen_comp
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LandenAGM

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **1 − 4abv = (a − b)^2 v when (a + b)^2 v = 1.** -/
theorem agm_comp (a b v : R) (hv : K.mul (K.mul (K.add a b) (K.add a b)) v = K.one) :
    K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul a b) v))) = K.mul (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) v := by
  have e : K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul a b) v)))
      = K.add (K.mul (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) v) (K.add K.one (K.neg (K.mul (K.mul (K.add a b) (K.add a b)) v))) := by lib_ring
  rw [e, hv]
  lib_ring

/-- **(1 + b/a)^2 a^2 v = 1.** -/
theorem agm_w (a b v ai : R) (ha : K.mul a ai = K.one) (hv : K.mul (K.mul (K.add a b) (K.add a b)) v = K.one) :
    K.mul (K.mul (K.add K.one (K.mul b ai)) (K.add K.one (K.mul b ai))) (K.mul (K.mul a a) v) = K.one := by
  have e : K.mul (K.mul (K.add K.one (K.mul b ai)) (K.add K.one (K.mul b ai))) (K.mul (K.mul a a) v)
      = K.mul (K.mul (K.add a (K.mul b (K.mul a ai))) (K.add a (K.mul b (K.mul a ai)))) v := by lib_ring
  rw [e, ha]
  have e2 : K.mul (K.mul (K.add a (K.mul b K.one)) (K.add a (K.mul b K.one))) v = K.mul (K.mul (K.add a b) (K.add a b)) v := by lib_ring
  rw [e2, hv]

/-- **4 (b/a)(a^2 v) = 4abv.** -/
theorem agm_lam (a b v ai : R) (ha : K.mul a ai = K.one) :
    K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul b ai) (K.mul (K.mul a a) v)) = K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul a b) v) := by
  have e : K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul b ai) (K.mul (K.mul a a) v)) = K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.mul a b) v) (K.mul a ai)) := by lib_ring
  rw [e, ha]
  lib_ring

/-- **1 − 4μ/(1 + μ)^2 = ((1 − μ)/(1 + μ))^2.** -/
theorem landen_comp (m w : R) (hw : K.mul (K.mul (K.add K.one m) (K.add K.one m)) w = K.one) :
    K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w))) = K.mul (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m))) w := by
  have e : K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul m w)))
      = K.add (K.mul (K.mul (K.add K.one (K.neg m)) (K.add K.one (K.neg m))) w) (K.add K.one (K.neg (K.mul (K.mul (K.add K.one m) (K.add K.one m)) w))) := by lib_ring
  rw [e, hw]
  lib_ring

end

end LandenAGM

#print axioms LandenAGM.agm_comp
#print axioms LandenAGM.agm_w
#print axioms LandenAGM.agm_lam
#print axioms LandenAGM.landen_comp
