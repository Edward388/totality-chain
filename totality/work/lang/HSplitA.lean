/-
  lang/HSplitA — dividing a polynomial by x − s at an approximate root (LGL P2d-0, T4, K7c, MG9d-1: the layer
  polynomial splits, toward AlgClos.Tower.galois). Over a commutative ring, synthetic division gives in polRing
      mk p = (x − s) · mk q + [p(s)]                                                              (div_mk)
  so an approximate root, p(s) = m e, gives mk p = (x − s) · mk q + [m] [e]                        (approx_factor)
  and a second approximate root s′ with an inverse of s′ − s up to D, b (s′ − s) = D + m E, is an approximate root
  of the quotient up to D:
      D · q(s′) = m · (b (e′ − e) − E q(s′))                                                       (quot_root)
  This is the step of the induction H ≡ Π (x − s_i) modulo m, losing the factor D at each root.
    div_mk, approx_factor, quot_root
  Lean 4 core plus lang/LinFac; proofs by hand (lib_ring), no axioms.
-/
import lang.LinFac
import lib.RingTac

namespace HSplitA

open DetChain LibRing
open LibPoly (ev divLin)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_add mk_mul)

section
variable {R : Type} (K : CRing R)

/-- **synthetic division in polRing.** -/
theorem div_mk (Z : ZTest K) (a : R) (p : List R) :
    mk K Z p = (polRing K Z).add ((polRing K Z).mul (mk K Z [K.neg a, K.one]) (mk K Z (divLin K a p).1))
      (mk K Z [ev K p a]) := by
  rw [← LibPoly.remainder K a p, ← mk_mul K Z, ← mk_add K Z]
  exact mk_eq K Z _ _ (LinFac.div_ext K a p)

/-- **an approximate root splits off a linear factor up to m.** -/
theorem approx_factor (Z : ZTest K) (a m e : R) (p : List R) (h : ev K p a = K.mul m e) :
    mk K Z p = (polRing K Z).add ((polRing K Z).mul (mk K Z [K.neg a, K.one]) (mk K Z (divLin K a p).1))
      ((polRing K Z).mul (mk K Z [m]) (mk K Z [e])) := by
  have hx : mk K Z [K.mul m e] = mk K Z (Found.Mot58.mulR K [m] [e]) := mk_eq K Z _ _ (fun i => by
    cases i with
    | zero =>
      show K.mul m e = K.add (K.mul m e) K.zero
      lib_ring
    | succ _ => rfl)
  rw [div_mk K Z a p, h, hx, mk_mul K Z [m] [e]]

/-- **a second approximate root is an approximate root of the quotient, up to D.** -/
theorem quot_root (s s' m e e' b D E : R) (p : List R) (he : ev K p s = K.mul m e) (he' : ev K p s' = K.mul m e')
    (hb : K.mul b (K.add s' (K.neg s)) = K.add D (K.mul m E)) :
    K.mul D (ev K (divLin K s p).1 s')
      = K.mul m (K.add (K.mul b (K.add e' (K.neg e))) (K.neg (K.mul E (ev K (divLin K s p).1 s')))) := by
  have hd := LibPoly.div_spec K s s' p
  rw [LibPoly.remainder K s p, he, he'] at hd
  have e1 : K.mul D (ev K (divLin K s p).1 s')
      = K.add (K.mul (K.add D (K.mul m E)) (ev K (divLin K s p).1 s')) (K.neg (K.mul (K.mul m E) (ev K (divLin K s p).1 s'))) := by
    lib_ring
  rw [e1, ← hb]
  have e2 : K.mul (K.mul b (K.add s' (K.neg s))) (ev K (divLin K s p).1 s')
      = K.mul b (K.mul (LibRing.sub K s' s) (ev K (divLin K s p).1 s')) := by
    show _ = K.mul b (K.mul (K.add s' (K.neg s)) _)
    lib_ring
  rw [e2]
  have e3 : K.mul (LibRing.sub K s' s) (ev K (divLin K s p).1 s') = K.add (K.mul m e') (K.neg (K.mul m e)) := by
    rw [hd]
    lib_ring
  rw [e3]
  lib_ring

end

end HSplitA

#print axioms HSplitA.div_mk
#print axioms HSplitA.approx_factor
#print axioms HSplitA.quot_root
