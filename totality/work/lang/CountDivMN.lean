/-
  lang/CountDivMN — LGL Shimura step, piece E9 (N_m divides N_(m n)). With Weil numbers α, β and the Lefschetz counts
  N_k = 1 + (α β)^k − α^k − β^k, combining the base change N_n(F_(q^m)) = N_(m n)(F_q) (lang/FrobBase) with the
  divisibility N_1 | N_n over F_(q^m) (lang/CountDiv):
      N_(m n) = N_m · G_n(α^m + β^m, α^m β^m)                                     (count_div_mn)
  so #E(F_(q^m)) divides #E(F_(q^(m n))) as polynomials in α, β (the inclusion E(F_(q^m)) ⊂ E(F_(q^(m n))) on the
  level of counts).
    count_div_mn
  Lean 4 core plus lang/CountDiv and lang/FrobBase; proofs by hand (rw), no axioms.
-/
import lang.CountDiv
import lang.FrobBase

namespace CountDivMN

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- **N_(m n) = N_m · G_n(α^m + β^m, α^m β^m).** -/
theorem count_div_mn (α β : R) (m n : Nat) :
    K.add (K.add K.one (powR K (K.mul α β) (m * n))) (K.neg (K.add (powR K α (m * n)) (powR K β (m * n))))
      = K.mul (K.add (K.add K.one (powR K (K.mul α β) m)) (K.neg (K.add (powR K α m) (powR K β m))))
          (CountDiv.GS K (K.add (powR K α m) (powR K β m)) (K.mul (powR K α m) (powR K β m)) n) := by
  rw [CountDiv.count_factor K α β m, ← FrobBase.pow_powR K (K.mul α β) m n, ← FrobBase.pow_powR K α m n,
    ← FrobBase.pow_powR K β m n, FrobBase.pow_mulB K α β m, CountDiv.count_div K (powR K α m) (powR K β m) n]

end

end CountDivMN

#print axioms CountDivMN.count_div_mn
