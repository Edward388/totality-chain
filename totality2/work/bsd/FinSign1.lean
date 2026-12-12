/-
  bsd/FinSign1.lean — T39 (goal G289f-4h-6, tool): the real (sign) obstruction for a class (d₁, d₂) of E_N when d₁
  and d₂ have opposite signs, for integers with X = d₁U², X − NT² = d₂V², Y² = X(X − NT²)(X + NT²):
    sign_pn    d₁ = D₁ ≥ 0, d₂ = −D₂:  X(X − NT²)(X + NT²) = 0 (a negative square otherwise)
    sign_np    d₁ = −D₁, d₂ = D₂ ≥ 0:  X − NT² = 0 (−D₁U² − NT² = D₂V²)
    fin_pn, fin_np   the contradictions with X, X ∓ NT² ≠ 0
  Lean 4 core plus bsd/FinObs.
-/
import bsd.FinObs

namespace FinSign1
open LibGcd LibInt SqRes Assemble3 FinObs

theorem sign_pn (N : Nat) (X Z Y U V : Int) (D1 D2 : Nat) (hX : X = Int.ofNat D1 * (U * U))
    (hXm : X - Int.ofNat N * (Z * Z) = -Int.ofNat D2 * (V * V))
    (h : Y * Y = X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z)))) :
    X * ((X - Int.ofNat N * (Z * Z)) * (X + Int.ofNat N * (Z * Z))) = 0 := by
  obtain ⟨un, hu⟩ := pm_exists U
  obtain ⟨vn, hv⟩ := pm_exists V
  obtain ⟨zn, hz⟩ := pm_exists Z
  obtain ⟨yn, hy⟩ := pm_exists Y
  have eU := pm_sq hu
  have eV := pm_sq hv
  have eZ := pm_sq hz
  have hXp : X + Int.ofNat N * (Z * Z) = Int.ofNat (D1 * (un * un) + N * (zn * zn)) := by
    rw [hX, eU, eZ]; lib_int
  have e : Int.ofNat (yn * yn)
      = -Int.ofNat (D1 * (un * un) * (D2 * (vn * vn) * (D1 * (un * un) + N * (zn * zn)))) := by
    rw [← pm_sq hy, h, hXp, hXm, hX, eU, eV]; lib_int
  obtain ⟨e1, _⟩ := neg_zero e
  rw [← h, pm_sq hy, e1]; rfl

theorem sign_np (N : Nat) (X Z U V : Int) (D1 D2 : Nat) (hX : X = -Int.ofNat D1 * (U * U))
    (hXm : X - Int.ofNat N * (Z * Z) = Int.ofNat D2 * (V * V)) : X - Int.ofNat N * (Z * Z) = 0 := by
  obtain ⟨un, hu⟩ := pm_exists U
  obtain ⟨vn, hv⟩ := pm_exists V
  obtain ⟨zn, hz⟩ := pm_exists Z
  have eU := pm_sq hu
  have eV := pm_sq hv
  have eZ := pm_sq hz
  have e : Int.ofNat (D2 * (vn * vn)) = -Int.ofNat (D1 * (un * un) + N * (zn * zn)) := by
    have e1 : Int.ofNat (D2 * (vn * vn)) = Int.ofNat D2 * (V * V) := by rw [eV]; rfl
    rw [e1, ← hXm, hX, eU, eZ]; lib_int
  obtain ⟨e1, _⟩ := neg_zero e
  rw [hXm, eV]
  show Int.ofNat (D2 * (vn * vn)) = 0
  rw [e1]; rfl

theorem fin_pn (N D1 D2 : Nat) (X T Y U V : Int) (hX : X = Int.ofNat D1 * (U * U))
    (hXm : X - Int.ofNat N * (T * T) = -Int.ofNat D2 * (V * V))
    (hY : Y * Y = X * ((X - Int.ofNat N * (T * T)) * (X + Int.ofNat N * (T * T))))
    (h0 : X ≠ 0) (h1 : X - Int.ofNat N * (T * T) ≠ 0) (h2 : X + Int.ofNat N * (T * T) ≠ 0) : False :=
  SqClass.mul_ne_zero' h0 (SqClass.mul_ne_zero' h1 h2) (sign_pn N X T Y U V D1 D2 hX hXm hY)

theorem fin_np (N D1 D2 : Nat) (X T U V : Int) (hX : X = -Int.ofNat D1 * (U * U))
    (hXm : X - Int.ofNat N * (T * T) = Int.ofNat D2 * (V * V)) (h1 : X - Int.ofNat N * (T * T) ≠ 0) : False :=
  h1 (sign_np N X T U V D1 D2 hX hXm)

end FinSign1

#print axioms FinSign1.sign_pn
#print axioms FinSign1.sign_np
#print axioms FinSign1.fin_pn
#print axioms FinSign1.fin_np
