/-
  lang/Dich11Cong — T51 / G4 (b1) at all n, steps (d1')–(d2) of the split/inert dichotomy for ℤ[θ], θ = (1 + √−11)/2,
  as integer identities (no ℤ/p arithmetic needed):
    z_root     p = 2s + 1, C² + 11 = p t, Z = (s + 1)(C + 1)  ⇒  Z² − Z + 3 = p Q   (Q explicit)
    en_cong    Z² − Z + 3 = p q₂, X = p q − Z Y  ⇒  X² + XY + 3Y² = p (q₂Y² + p q² − 2qZY + qY)
  With Sq11 (C² ≡ −11) and a Thue-grid collision X + ZY ≡ 0 (mod p) this gives p | N(X + Yθ).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Dich11Cong

theorem z_root_id (C s t : Int) :
    (s + 1) * (C + 1) * ((s + 1) * (C + 1)) - (s + 1) * (C + 1) + 3
      = (2 * s + 1) * ((s + 1) * (s + 1) * (t + 2 * C * (C + 1) + (2 * s + 1) * ((C + 1) * (C + 1)))
          - (2 * s + 3) * ((s + 1) * (C + 1) * ((s + 1) * (C + 1)) - (s + 1) * (C + 1) + 3))
        + (s + 1) * (s + 1) * (C * C + 11 - (2 * s + 1) * t) := by
  lib_int

theorem z_root (C s t : Int) (h : C * C + 11 = (2 * s + 1) * t) :
    ∃ Q, (s + 1) * (C + 1) * ((s + 1) * (C + 1)) - (s + 1) * (C + 1) + 3 = (2 * s + 1) * Q := by
  refine ⟨(s + 1) * (s + 1) * (t + 2 * C * (C + 1) + (2 * s + 1) * ((C + 1) * (C + 1)))
          - (2 * s + 3) * ((s + 1) * (C + 1) * ((s + 1) * (C + 1)) - (s + 1) * (C + 1) + 3), ?_⟩
  have e0 : C * C + 11 - (2 * s + 1) * t = 0 := by rw [h]; lib_int
  exact (z_root_id C s t).trans (by rw [e0]; lib_int)

theorem en_cong_id (Y Z p q q2 : Int) :
    (p * q - Z * Y) * (p * q - Z * Y) + (p * q - Z * Y) * Y + 3 * (Y * Y)
      = p * (q2 * (Y * Y) + p * (q * q) - 2 * q * Z * Y + q * Y) + (Z * Z - Z + 3 - p * q2) * (Y * Y) := by
  lib_int

theorem en_cong (X Y Z p q q2 : Int) (hz : Z * Z - Z + 3 = p * q2) (hx : X = p * q - Z * Y) :
    X * X + X * Y + 3 * (Y * Y) = p * (q2 * (Y * Y) + p * (q * q) - 2 * q * Z * Y + q * Y) := by
  have e0 : Z * Z - Z + 3 - p * q2 = 0 := by rw [hz]; lib_int
  rw [hx, en_cong_id Y Z p q q2, e0]
  lib_int

end Dich11Cong

#print axioms Dich11Cong.z_root_id
#print axioms Dich11Cong.z_root
#print axioms Dich11Cong.en_cong_id
#print axioms Dich11Cong.en_cong
