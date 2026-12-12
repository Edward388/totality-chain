/-
  ym/VPair — T45, G56e-4b5a/4b5f: the pair algebra of the diagonal regrouping, for g(k) = 2k·y^{k²}:
    prod_g   g(m)·g(m+2u) = 4·m(m+2u)·y^{2(m+u)² + 2u²}
  so with M = m+u the pair term of the u gap is 4y^{2M²}[φ(u) − φ(u+1)], φ(d) = (M² − d²)y^{2d²}
  (m(m+2u) = M² − u²).
    pair_le  f = e + t:   g(j+2e+1)g(j+2f+1) − g(j+2e)g(j+2f+2)
                          = 4[(j+2e+1)(j+2e+1+2t)·y^{2M²+2t²} − (j+2e)(j+2e+2t+2)·y^{2M²+2(t+1)²}],  M = j+2e+1+t.
  Lean 4 core only, no axioms.
-/
import ym.VFourG

namespace VPair

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem prod_g (y : R) (m u : Nat) :
    K.mul (VFourG.g K y m) (VFourG.g K y (m + 2 * u))
      = K.mul (K.mul (cN K 4) (cN K (m * (m + 2 * u)))) (pwR K y (2 * ((m + u) * (m + u)) + 2 * (u * u))) := by
  unfold VFourG.g
  have e : K.mul (pwR K y (m * m)) (pwR K y ((m + 2 * u) * (m + 2 * u)))
      = pwR K y (2 * ((m + u) * (m + u)) + 2 * (u * u)) :=
    VFourG.pp K y _ _ _ (by lib_nat)
  rw [← e]
  repeat (first | rw [SU2CharExp.cN_mul] | rw [SU2Char.cN_add])
  generalize pwR K y (m * m) = P1
  generalize pwR K y ((m + 2 * u) * (m + 2 * u)) = P2
  generalize cN K m = Mv
  generalize cN K u = U
  unfold SU2Char.cN
  ring_z

theorem pair_le (y : R) (j e t : Nat) :
    K.add (K.mul (VFourG.g K y (j + 2 * e + 1)) (VFourG.g K y (j + 2 * (e + t) + 1)))
        (K.neg (K.mul (VFourG.g K y (j + 2 * e)) (VFourG.g K y (j + 2 * (e + t) + 2))))
      = K.add (K.mul (K.mul (cN K 4) (cN K ((j + 2 * e + 1) * (j + 2 * e + 1 + 2 * t))))
            (pwR K y (2 * ((j + 2 * e + 1 + t) * (j + 2 * e + 1 + t)) + 2 * (t * t))))
          (K.neg (K.mul (K.mul (cN K 4) (cN K ((j + 2 * e) * (j + 2 * e + 2 * (t + 1)))))
            (pwR K y (2 * ((j + 2 * e + 1 + t) * (j + 2 * e + 1 + t)) + 2 * ((t + 1) * (t + 1)))))) := by
  rw [show j + 2 * (e + t) + 1 = j + 2 * e + 1 + 2 * t by lib_nat,
    show j + 2 * (e + t) + 2 = j + 2 * e + 2 * (t + 1) by lib_nat, prod_g, prod_g,
    show j + 2 * e + (t + 1) = j + 2 * e + 1 + t by lib_nat]

theorem pair_gt (y : R) (j f t : Nat) :
    K.add (K.mul (VFourG.g K y (j + 2 * (f + t + 1) + 1)) (VFourG.g K y (j + 2 * f + 1)))
        (K.neg (K.mul (VFourG.g K y (j + 2 * (f + t + 1))) (VFourG.g K y (j + 2 * f + 2))))
      = K.add (K.mul (K.mul (cN K 4) (cN K ((j + 2 * f + 1) * (j + 2 * f + 1 + 2 * (t + 1)))))
            (pwR K y (2 * ((j + 2 * f + 2 + t) * (j + 2 * f + 2 + t)) + 2 * ((t + 1) * (t + 1)))))
          (K.neg (K.mul (K.mul (cN K 4) (cN K ((j + 2 * f + 2) * (j + 2 * f + 2 + 2 * t))))
            (pwR K y (2 * ((j + 2 * f + 2 + t) * (j + 2 * f + 2 + t)) + 2 * (t * t))))) := by
  rw [show j + 2 * (f + t + 1) + 1 = j + 2 * f + 1 + 2 * (t + 1) by lib_nat,
    show j + 2 * (f + t + 1) = j + 2 * f + 2 + 2 * t by lib_nat,
    K.mul_comm (VFourG.g K y (j + 2 * f + 1 + 2 * (t + 1))), K.mul_comm (VFourG.g K y (j + 2 * f + 2 + 2 * t)),
    prod_g, prod_g, show j + 2 * f + 1 + (t + 1) = j + 2 * f + 2 + t by lib_nat]

/-- φ_M(d) = (M² − d²)·y^{2d²} -/
def phi (y : R) (M d : Nat) : R :=
  K.mul (K.add (K.mul (cN K M) (cN K M)) (K.neg (K.mul (cN K d) (cN K d)))) (pwR K y (2 * (d * d)))

theorem prod_gM (y : R) (m u : Nat) :
    K.mul (VFourG.g K y m) (VFourG.g K y (m + 2 * u))
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((m + u) * (m + u))))) (phi K y (m + u) u) := by
  rw [prod_g, GKS.pwR_add]
  unfold phi
  generalize pwR K y (2 * ((m + u) * (m + u))) = W
  generalize pwR K y (2 * (u * u)) = H
  repeat (first | rw [SU2CharExp.cN_mul] | rw [SU2Char.cN_add])
  generalize cN K m = Mv
  generalize cN K u = U
  unfold SU2Char.cN
  ring_z

end VPair

#print axioms VPair.prod_g
#print axioms VPair.pair_le
#print axioms VPair.pair_gt
#print axioms VPair.prod_gM
