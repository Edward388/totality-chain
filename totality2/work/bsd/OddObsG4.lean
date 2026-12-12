/-
  bsd/OddObsG4.lean — T39 (goal G289f-4h-7b, tool): the odd-prime case p ∣ a, p ∣ n, p ∣ d (all three) for
      e2 : (p·a₁)(p·a₁)(p·d₁)·U² + (p·a₁)(p·d₁)(p·n₁)·T² = W²,
  the conic x + n = a·d·w². From p³ ∣ W² follow p ∣ W and p ∣ W/p, so (a₁²d₁)·U² + (a₁d₁n₁)·T² = p·W₂²,
  and if that binary form is anisotropic modulo p, p ∣ U and p ∣ T.
    case_pand
  Lean 4 core plus bsd/OddObsG3.
-/
import bsd.OddObsG3

namespace OddObsG4
open LibGcd LibInt SqRes Res97b Adic2 OddObs

theorem case_pand (p ac nc : Nat) (hp : 0 < p) (ht : tabQ p ac nc = true) (t1 : tab1 p 1 = true)
    (a1 n1 d1 : Int) (hac : IDv (Int.ofNat p) (Int.ofNat ac - a1 * a1 * d1))
    (hnc : IDv (Int.ofNat p) (Int.ofNat nc - a1 * d1 * n1)) (h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1))
    (U W T : Int)
    (e2 : ((Int.ofNat p * a1) * (Int.ofNat p * a1) * (Int.ofNat p * d1)) * (U * U)
      + ((Int.ofNat p * a1) * (Int.ofNat p * d1) * (Int.ofNat p * n1)) * (T * T) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) T := by
  have hp0 := ofNat_ne p hp
  have eR : Int.ofNat p * (Int.ofNat p * (Int.ofNat p * ((a1 * a1 * d1) * (U * U) + (a1 * d1 * n1) * (T * T))))
      = W * W := by
    rw [← e2]; lib_int
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1
      ⟨Int.ofNat p * (Int.ofNat p * ((a1 * a1 * d1) * (U * U) + (a1 * d1 * n1) * (T * T))), by
        rw [← eR]; lib_int⟩
  obtain ⟨W1, eW⟩ := hW
  have e3 : Int.ofNat p * (Int.ofNat p * (Int.ofNat p * ((a1 * a1 * d1) * (U * U) + (a1 * d1 * n1) * (T * T))))
      = Int.ofNat p * (Int.ofNat p * (W1 * W1)) := by
    rw [eR, eW]; lib_int
  have e4 := CopReduce.int_cancel hp0 (CopReduce.int_cancel hp0 e3)
  have hW1 : IDv (Int.ofNat p) W1 :=
    zero1 p 1 hp t1 1 W1 h1 ⟨(a1 * a1 * d1) * (U * U) + (a1 * d1 * n1) * (T * T), by rw [← e4]; lib_int⟩
  obtain ⟨W2, eW1⟩ := hW1
  have e5 : Int.ofNat p * ((a1 * a1 * d1) * (U * U) + (a1 * d1 * n1) * (T * T))
      = Int.ofNat p * (Int.ofNat p * (W2 * W2)) := by
    rw [e4, eW1]; lib_int
  have e6 := CopReduce.int_cancel hp0 e5
  exact aniso p ac nc hp ht (a1 * a1 * d1) (a1 * d1 * n1) U T hac hnc ⟨W2 * W2, e6⟩

end OddObsG4

#print axioms OddObsG4.case_pand
