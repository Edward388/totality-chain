/-
  lang/KumDiag — LGL Shimura step, piece E10 (the duplication formula is the diagonal of the Kummer biquadratic). On the
  diagonal x_1 = x_2 = x the coefficients of lang/ChordKummer become
      C(x, x) = 2 f(x),   B(x, x) = Φ(x)                                                     (kC_diag, kB_diag)
  with Φ of lang/TangentKummer, so W(x, x, X) = −4 f(x) X + Φ(x), and the doubled point satisfies
      W(x(P), x(P), x(2P)) = 0                                                                (kW_dbl)
  i.e. the tangent case is the same biquadratic relation as the chord case (lang/KumQuad), as the x-only route needs.
    kC_diag, kB_diag, kW_diag, kW_dbl
  Lean 4 core plus lang/KumSym and lang/TangentKummer; proofs by hand (lib_ring), no axioms.
-/
import lang.KumSym
import lang.TangentKummer

namespace KumDiag

open DetChain LibRing ChordThird ChordPoint TangentThird TangentPoint ChordKummer TangentKummer KumSym

section
variable {R : Type} (K : CRing R)

theorem kC_diag (a2 a4 a6 x : R) : kC K a2 a4 a6 x x = K.mul (K.add K.one K.one) (fW K a2 a4 a6 x) := by
  unfold kC fW gc
  lib_ring

theorem kB_diag (a2 a4 a6 x : R) : kB K a2 a4 a6 x x = phi K a2 a4 a6 x := by
  unfold kB phi
  lib_ring

theorem kW_diag (a2 a4 a6 x X : R) :
    kW K a2 a4 a6 x x X = K.add (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (fW K a2 a4 a6 x) X))) (phi K a2 a4 a6 x) := by
  unfold kW
  rw [kC_diag K a2 a4 a6 x, kB_diag K a2 a4 a6 x]
  lib_ring

/-- **x(2P) is a root of W(x(P), x(P), ·).** -/
theorem kW_dbl (a2 a4 a6 x1 y1 e : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one) :
    kW K a2 a4 a6 x1 x1 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) = K.zero := by
  rw [kW_diag K a2 a4 a6 x1 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1), kum_dbl K a2 a4 a6 x1 y1 e h1 he, ← h1]
  have k : K.add (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul y1 y1) (K.mul (K.mul e e) (phi K a2 a4 a6 x1)))))
        (phi K a2 a4 a6 x1)
      = K.mul (phi K a2 a4 a6 x1) (K.add K.one (K.neg (K.mul (K.mul e (K.add y1 y1)) (K.mul e (K.add y1 y1))))) := by
    lib_ring
  rw [k, he]
  lib_ring

end

end KumDiag

#print axioms KumDiag.kC_diag
#print axioms KumDiag.kB_diag
#print axioms KumDiag.kW_diag
#print axioms KumDiag.kW_dbl
