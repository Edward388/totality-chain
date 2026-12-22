/-
  lang/KummerEt2 — LGL Shimura step, piece E1 (a Kummer example): x^2 − u is standard étale over R when 2u is a unit.
  With w (2u) = 1 the polynomials a = −2w and b = w x give a (x^2 − u) + b (2x) = 1 coefficientwise (kummer2_cert,
  each coefficient by lib_ring), so at every root x of x^2 − u the derivative 2x is a unit (kummer2_unit, from
  lang/StdEtale.deriv_unit): the square-root covering is étale away from 2u = 0.
    fK, aK, bK, kummer2_cert, kummer2_unit
  Lean 4 core plus lang/StdEtale; proofs by hand (lib_ring), no axioms.
-/
import lang.StdEtale
import lib.RingTac

namespace KummerEt2

open DetChain LibRing LibPoly StdEtale

section
variable {R : Type} (K : CRing R)

/-- x^2 − u. -/
def fK (u : R) : List R := [K.neg u, K.zero, K.one]

/-- a = −2w. -/
def aK (w : R) : List R := [K.neg (K.add w w)]

/-- b = w x. -/
def bK (w : R) : List R := [K.zero, w]

/-- **an étale certificate for x^2 − u when w (2u) = 1.** -/
theorem kummer2_cert (u w : R) (hw : K.mul w (K.mul (K.add K.one K.one) u) = K.one) :
    Cert K (fK K u) (aK K w) (bK K w) := by
  show (K.add (K.add (K.add (K.mul (K.neg (K.add w w)) (K.neg u)) K.zero) (K.add (K.mul K.zero (K.add K.zero K.zero)) K.zero)) (K.neg K.one)) = K.zero ∧ ((K.add (K.mul (K.neg (K.add w w)) K.zero) (K.add (K.mul K.zero (K.add K.one (K.add K.one K.zero))) (K.add (K.mul w (K.add K.zero K.zero)) K.zero))) = K.zero ∧ ((K.add (K.mul (K.neg (K.add w w)) K.one) (K.add (K.mul K.zero K.zero) (K.mul w (K.add K.one (K.add K.one K.zero))))) = K.zero ∧ ((K.mul w K.zero) = K.zero ∧ True)))
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · have e : (K.add (K.add (K.add (K.mul (K.neg (K.add w w)) (K.neg u)) K.zero) (K.add (K.mul K.zero (K.add K.zero K.zero)) K.zero)) (K.neg K.one)) = K.add (K.mul w (K.mul (K.add K.one K.one) u)) (K.neg K.one) := by lib_ring
    rw [e, hw]
    lib_ring
  · lib_ring
  · lib_ring
  · lib_ring

/-- **at a root x of x^2 − u the derivative 2x is a unit.** -/
theorem kummer2_unit (u w : R) (hw : K.mul w (K.mul (K.add K.one K.one) u) = K.one) (x : R)
    (h0 : ev K (fK K u) x = K.zero) : K.mul (ev K (bK K w) x) (ev K (derP K (fK K u)) x) = K.one :=
  deriv_unit K (fK K u) (aK K w) (bK K w) (kummer2_cert K u w hw) x h0

end

end KummerEt2

#print axioms KummerEt2.fK
#print axioms KummerEt2.aK
#print axioms KummerEt2.bK
#print axioms KummerEt2.kummer2_cert
#print axioms KummerEt2.kummer2_unit
