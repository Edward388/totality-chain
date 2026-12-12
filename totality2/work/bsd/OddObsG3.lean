/-
  bsd/OddObsG3.lean — T39 (goal G289f-4h-7a, tool): the odd-prime case p ∣ a, p ∣ n, p ∤ d for
      e1 : (p·a₁)·U² − (p·n₁)·Z² = d·V²:
  p ∣ d·V² gives p ∣ V, then a₁U² − n₁Z² = p·d·V₁², and if a₁u² − n₁z² is anisotropic modulo p, p ∣ U and p ∣ Z.
    case_pan
  Lean 4 core plus bsd/OddObsG.
-/
import bsd.OddObsG

namespace OddObsG3
open LibGcd LibInt SqRes Res97b Adic2 OddObs

theorem case_pan (p ac nc dc : Nat) (hp : 0 < p) (ht : tabQ p ac nc = true) (t1 : tab1 p dc = true)
    (a1 n1 d : Int) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a1)) (hnc : IDv (Int.ofNat p) (Int.ofNat nc + n1))
    (hdc : IDv (Int.ofNat p) (Int.ofNat dc - d))
    (U V Z : Int) (e1 : (Int.ofNat p * a1) * (U * U) - (Int.ofNat p * n1) * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  have hV : IDv (Int.ofNat p) V :=
    zero1 p dc hp t1 d V hdc ⟨a1 * (U * U) - n1 * (Z * Z), by rw [← e1]; lib_int⟩
  obtain ⟨V1, eV⟩ := hV
  have e2 : Int.ofNat p * (a1 * (U * U) - n1 * (Z * Z)) = Int.ofNat p * (Int.ofNat p * (d * (V1 * V1))) := by
    have e : Int.ofNat p * (a1 * (U * U) - n1 * (Z * Z))
        = (Int.ofNat p * a1) * (U * U) - (Int.ofNat p * n1) * (Z * Z) := by lib_int
    rw [e, e1, eV]; lib_int
  have e3 := CopReduce.int_cancel (ofNat_ne p hp) e2
  have hnc' : IDv (Int.ofNat p) (Int.ofNat nc - -n1) := by
    obtain ⟨c, hc⟩ := hnc
    exact ⟨c, by rw [← hc]; lib_int⟩
  exact aniso p ac nc hp ht a1 (-n1) U Z hac hnc' ⟨d * (V1 * V1), by
    have e : a1 * (U * U) + (-n1) * (Z * Z) = a1 * (U * U) - n1 * (Z * Z) := by lib_int
    rw [e, e3]⟩

end OddObsG3

#print axioms OddObsG3.case_pan
