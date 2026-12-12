/-
  bsd/SignObs.lean — T39 (goal G289e-6f): the sign obstruction at ∞ for the classes (1, −D) of E_n (n = 42486).
  If X = U², X − nZ² = −D·V² (D ≥ 0) and Y² = X(X − nZ²)(X + nZ²), then Y² = −(natural number), so the product is 0.
    sign_obs    X = U², X − nZ² = −D·V²  ⇒  X(X − nZ²)(X + nZ²) = 0
  Lean 4 core plus bsd/SqRes (PM, pm_exists, pm_sq, neg_zero).
-/
import bsd.SqRes

set_option maxRecDepth 100000

namespace SignObs
open LibInt SqRes

theorem sign_obs (X Z Y U V : Int) (D : Nat) (hX : X = U * U) (hXm : X - 42486 * (Z * Z) = -Int.ofNat D * (V * V))
    (h : Y * Y = X * ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z)))) :
    X * ((X - 42486 * (Z * Z)) * (X + 42486 * (Z * Z))) = 0 := by
  obtain ⟨un, hu⟩ := pm_exists U
  obtain ⟨vn, hv⟩ := pm_exists V
  obtain ⟨zn, hz⟩ := pm_exists Z
  obtain ⟨yn, hy⟩ := pm_exists Y
  have eU := pm_sq hu
  have eV := pm_sq hv
  have eZ := pm_sq hz
  -- X + nZ² = U² + nZ² ≥ 0
  have hXp : X + 42486 * (Z * Z) = Int.ofNat (un * un + 42486 * (zn * zn)) := by
    rw [hX, eU, eZ]; lib_int
  have e : Int.ofNat (yn * yn) = -Int.ofNat (un * un * (D * (vn * vn) * (un * un + 42486 * (zn * zn)))) := by
    rw [← pm_sq hy, h, hXp, hXm, hX, eU, eV]; lib_int
  obtain ⟨e1, _⟩ := neg_zero e
  rw [← h, pm_sq hy, e1]; rfl

end SignObs

#print axioms SignObs.sign_obs
