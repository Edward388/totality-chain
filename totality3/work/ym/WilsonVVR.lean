/-
  ym/WilsonVVR — T45, G76a (field form): for complete truncation windows (T + 1 < Kk) the y^{T+1}-coefficient of
  the Wilson VV inequality is nonnegative:
      (m+1)(m+3)[A_mA_{m+2}]_{T+1} + (m+3)²[A_{m+2}²]_T ≤ (m+2)²[A_{m+1}²]_{T+1} + (m+2)(m+4)[A_{m+1}A_{m+3}]_T,
  obtained from WilsonVV.vv_nat by multiplying with (T+1)!·(T+2m+6)! (WilsonTuranF.coG / coF).
  Lean 4 core only, no axioms.
-/
import ym.WilsonVV

namespace WilsonVVR

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the VV coefficient inequality for the truncated Wilson series, complete windows** -/
theorem vv_co (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m Kk T : Nat) (hT : T + 1 < Kk) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3)))
          (co K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) (T + 1)))
        (K.mul (cN K ((m + 3) * (m + 3)))
          (co K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) T)))
      (K.add (K.mul (cN K ((m + 2) * (m + 2)))
          (co K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 1) Kk)) (T + 1)))
        (K.mul (cN K ((m + 2) * (m + 4)))
          (co K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 3) Kk)) T))) := by
  generalize ea : co K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) (T + 1) = a
  generalize eb : co K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) T = b
  generalize ec : co K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 1) Kk)) (T + 1) = c
  generalize ed : co K (mulL K (WilsonTuranF.pL K O F (m + 1) Kk) (WilsonTuranF.pL K O F (m + 3) Kk)) T = d
  have eA : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 5))) a = cN K (WilsonTuran.antiN (WilsonTuran.gG Kk (m + 1)) (T + 1)) := by
    have := WilsonTuranF.coG K O F h1 h10 m Kk (T + 1)
    rw [show T + 1 + 2 * (m + 1) + 2 = T + 2 * m + 5 by lib_nat, ea] at this; exact this
  have eC : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 5))) c = cN K (WilsonTuran.antiN (WilsonTuran.gF Kk (m + 1)) (T + 1)) := by
    have := WilsonTuranF.coF K O F h1 h10 m Kk (T + 1)
    rw [show T + 1 + 2 * (m + 1) + 2 = T + 2 * m + 5 by lib_nat, ec] at this; exact this
  have eB : K.mul (cN K (fact T * fact (T + 2 * m + 6))) b = cN K (WilsonTuran.antiN (WilsonTuran.gF Kk (m + 2)) T) := by
    have := WilsonTuranF.coF K O F h1 h10 (m + 1) Kk T
    rw [show T + 2 * (m + 1 + 1) + 2 = T + 2 * m + 6 by lib_nat] at this
    rw [← eb]; exact this
  have eD : K.mul (cN K (fact T * fact (T + 2 * m + 6))) d = cN K (WilsonTuran.antiN (WilsonTuran.gG Kk (m + 2)) T) := by
    have := WilsonTuranF.coG K O F h1 h10 (m + 1) Kk T
    rw [show T + 2 * (m + 1 + 1) + 2 = T + 2 * m + 6 by lib_nat] at this
    rw [← ed]; exact this
  have hD1 : cN K (fact (T + 1) * fact (T + 2 * m + 6))
      = K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 5))) (cN K (T + 2 * m + 6)) := by
    rw [← cN_mul K]
    show cN K (fact (T + 1) * (fact (T + 2 * m + 5) * (T + 2 * m + 5 + 1))) = _
    rw [show fact (T + 1) * (fact (T + 2 * m + 5) * (T + 2 * m + 5 + 1))
      = fact (T + 1) * fact (T + 2 * m + 5) * (T + 2 * m + 6) by lib_nat]
  have hD2 : cN K (fact (T + 1) * fact (T + 2 * m + 6))
      = K.mul (cN K (fact T * fact (T + 2 * m + 6))) (cN K (T + 1)) := by
    rw [← cN_mul K]
    show cN K (fact T * (T + 1) * fact (T + 2 * m + 6)) = _
    rw [show fact T * (T + 1) * fact (T + 2 * m + 6) = fact T * fact (T + 2 * m + 6) * (T + 1) by lib_nat]
  have hp := WilsonTuranF.fpos K O h1 h10 (T + 1) (T + 2 * m + 6)
  refine GridQ.cancel K O F _ _ _ hp.1 hp.2 ?_
  have nat := WilsonVV.vv_nat m Kk T hT
  have le := cN_mono K O h1 _ _ nat
  have L : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 6)))
      (K.add (K.mul (cN K ((m + 1) * (m + 3))) a) (K.mul (cN K ((m + 3) * (m + 3))) b))
      = cN K ((m + 1) * (m + 3) * (T + 2 * m + 6) * WilsonTuran.antiN (WilsonTuran.gG Kk (m + 1)) (T + 1)
          + (m + 3) * (m + 3) * (T + 1) * WilsonTuran.antiN (WilsonTuran.gF Kk (m + 2)) T) := by
    rw [cN_add K, cN_mul K ((m + 1) * (m + 3) * (T + 2 * m + 6)), cN_mul K ((m + 3) * (m + 3) * (T + 1)),
      cN_mul K ((m + 1) * (m + 3)) (T + 2 * m + 6), cN_mul K ((m + 3) * (m + 3)) (T + 1), ← eA, ← eB]
    have e : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 6)))
        (K.add (K.mul (cN K ((m + 1) * (m + 3))) a) (K.mul (cN K ((m + 3) * (m + 3))) b))
        = K.add (K.mul (K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 5))) (cN K (T + 2 * m + 6)))
            (K.mul (cN K ((m + 1) * (m + 3))) a))
          (K.mul (K.mul (cN K (fact T * fact (T + 2 * m + 6))) (cN K (T + 1))) (K.mul (cN K ((m + 3) * (m + 3))) b)) := by
      rw [← hD1, ← hD2]; lib_ring
    rw [e]; lib_ring
  have Rr : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 6)))
      (K.add (K.mul (cN K ((m + 2) * (m + 2))) c) (K.mul (cN K ((m + 2) * (m + 4))) d))
      = cN K ((m + 2) * (m + 2) * (T + 2 * m + 6) * WilsonTuran.antiN (WilsonTuran.gF Kk (m + 1)) (T + 1)
          + (m + 2) * (m + 4) * (T + 1) * WilsonTuran.antiN (WilsonTuran.gG Kk (m + 2)) T) := by
    rw [cN_add K, cN_mul K ((m + 2) * (m + 2) * (T + 2 * m + 6)), cN_mul K ((m + 2) * (m + 4) * (T + 1)),
      cN_mul K ((m + 2) * (m + 2)) (T + 2 * m + 6), cN_mul K ((m + 2) * (m + 4)) (T + 1), ← eC, ← eD]
    have e : K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 6)))
        (K.add (K.mul (cN K ((m + 2) * (m + 2))) c) (K.mul (cN K ((m + 2) * (m + 4))) d))
        = K.add (K.mul (K.mul (cN K (fact (T + 1) * fact (T + 2 * m + 5))) (cN K (T + 2 * m + 6)))
            (K.mul (cN K ((m + 2) * (m + 2))) c))
          (K.mul (K.mul (cN K (fact T * fact (T + 2 * m + 6))) (cN K (T + 1))) (K.mul (cN K ((m + 2) * (m + 4))) d)) := by
      rw [← hD1, ← hD2]; lib_ring
    rw [e]; lib_ring
  rw [L, Rr]; exact le

end WilsonVVR

#print axioms WilsonVVR.vv_co
