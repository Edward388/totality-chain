/-
  bsd/OddObsG2.lean — T39 (goal G289f-4h-7, tool): a further odd-prime obstruction for a class (d₁, d) of E_n,
  read from the second equation. For integers with
      e1 : a·U² − (p·n₁)·Z² = d·V²,      e2 : e·U² + f·Z² = W²,   p ∣ f,
  if e·u² − w² is anisotropic modulo p, d and n₁ are units modulo p, then p ∣ U and p ∣ Z:
  e2 gives p ∣ U, p ∣ W; then e1 gives p ∣ V, and p² ∣ p·n₁·Z² gives p ∣ Z.
    case_eG
  Lean 4 core plus bsd/OddObsG.
-/
import bsd.OddObsG

namespace OddObsG2
open LibGcd LibInt SqRes Res97b Adic2 OddObs

theorem case_eG (p ec mc dc n1c : Nat) (hp : 0 < p) (ht : tabQ p ec mc = true) (t2 : tab1 p dc = true)
    (t3 : tab1 p n1c = true) (a d n1 e f : Int) (hec : IDv (Int.ofNat p) (Int.ofNat ec - e))
    (hmc : IDv (Int.ofNat p) (Int.ofNat mc + 1)) (hdc : IDv (Int.ofNat p) (Int.ofNat dc - d))
    (hn1 : IDv (Int.ofNat p) (Int.ofNat n1c - n1)) (hf : IDv (Int.ofNat p) f)
    (U V W Z : Int) (e1 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) = d * (V * V))
    (e2 : e * (U * U) + f * (Z * Z) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨f1, ef⟩ := hf
  have s2 : IDv (Int.ofNat p) (e * (U * U) + (-1) * (W * W)) := by
    refine ⟨-(f1 * (Z * Z)), ?_⟩
    have e' : e * (U * U) + (-1) * (W * W) = (e * (U * U) + f * (Z * Z) - W * W) - f * (Z * Z) := by lib_int
    have e0 : e * (U * U) + f * (Z * Z) - W * W = 0 := by rw [e2]; lib_int
    rw [e', e0, ef]; lib_int
  have hmc' : IDv (Int.ofNat p) (Int.ofNat mc - -1) := by
    obtain ⟨c, hc⟩ := hmc
    exact ⟨c, by rw [← hc]; lib_int⟩
  have ⟨hU, _⟩ := aniso p ec mc hp ht e (-1) U W hec hmc' s2
  refine ⟨hU, ?_⟩
  obtain ⟨U1, eU⟩ := hU
  have hV : IDv (Int.ofNat p) V :=
    zero1 p dc hp t2 d V hdc ⟨Int.ofNat p * (a * (U1 * U1)) - n1 * (Z * Z), by rw [← e1, eU]; lib_int⟩
  obtain ⟨V1, eV⟩ := hV
  have e3 : Int.ofNat p * (n1 * (Z * Z))
      = Int.ofNat p * (Int.ofNat p * (a * (U1 * U1)) - Int.ofNat p * (d * (V1 * V1))) := by
    have e : Int.ofNat p * (n1 * (Z * Z))
        = Int.ofNat p * (Int.ofNat p * (a * (U1 * U1)) - Int.ofNat p * (d * (V1 * V1)))
          - (a * (U * U) - (Int.ofNat p * n1) * (Z * Z) - d * (V * V)) := by rw [eU, eV]; lib_int
    have e0 : a * (U * U) - (Int.ofNat p * n1) * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
    rw [e, e0]; lib_int
  have e4 := CopReduce.int_cancel (ofNat_ne p hp) e3
  exact zero1 p n1c hp t3 n1 Z hn1 ⟨a * (U1 * U1) - d * (V1 * V1), by rw [e4]; lib_int⟩

end OddObsG2

#print axioms OddObsG2.case_eG
