/-
  ym/BooleBnd — T45, G56e-4b5 (b′): the Boole alternating sum BooleAlt.alt equals ThetaDup3.altT, so the
  bound 0 ≤ Alt_n(H) ≤ H_0 for nonnegative nonincreasing H applies (used on the Boole remainder Δ^K G).
      sg_eq       AltDiff.sg n = AltSplit.sgn n
      alt_eq      BooleAlt.alt G n = ThetaDup3.altT G 0 n
      alt_bnd     H ≥ 0, H nonincreasing ⇒ 0 ≤ Alt_n(H) ≤ H 0
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.ThetaDup3

namespace BooleBnd

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

theorem sg_eq : ∀ n, AltDiff.sg K n = AltSplit.sgn K n
  | 0 => rfl
  | n + 1 => by
    show K.neg (AltDiff.sg K n) = _
    rw [AltSplit.sgn_succ, sg_eq n]

theorem alt_eq (G : Nat → R) : ∀ n, BooleAlt.alt K G n = ThetaDup3.altT K G 0 n
  | 0 => rfl
  | n + 1 => by
    rw [ThetaDup3.altT_back, ← alt_eq G n, sg_eq, Nat.zero_add]
    rfl

theorem alt_bnd (O : ORing K) (H : Nat → R) (hdec : ∀ c, O.le (H (c + 1)) (H c)) (hnn : ∀ c, O.le K.zero (H c))
    (n : Nat) : O.le K.zero (BooleAlt.alt K H n) ∧ O.le (BooleAlt.alt K H n) (H 0) := by
  rw [alt_eq]
  exact ThetaDup3.altT_bnd K O H hdec hnn n 0

end BooleBnd

#print axioms BooleBnd.sg_eq
#print axioms BooleBnd.alt_eq
#print axioms BooleBnd.alt_bnd
