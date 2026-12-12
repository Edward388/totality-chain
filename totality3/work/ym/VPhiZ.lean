/-
  ym/VPhiZ — T45, G56e-4b5f (a): the antidiagonal bracket of VAntiT in the Z = y² polynomial form of VXL:
      Σ_{k ≤ T} [φ_M(|2k − T|) − φ_M(|2k − T − 1|)] = VXL.AL (y²) T M                       (sum_phi)
  Lean 4 core only, no axioms.
-/
import ym.VAntiT
import ym.VXL

namespace VPhiZ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem pw2 (y : R) : ∀ n, LibRing.pw K (pwR K y 2) n = pwR K y (2 * n)
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by lib_nat]
    show K.mul (LibRing.pw K (pwR K y 2) n) (K.mul (K.mul K.one y) y) = K.mul (K.mul (pwR K y (2 * n)) y) y
    rw [pw2 y n]
    generalize pwR K y (2 * n) = p
    lib_ring

theorem phi_Z (y : R) (M d : Nat) :
    VPair.phi K y M d = K.mul (VXL.sub K (cN K (M * M)) (cN K (d * d))) (LibRing.pw K (pwR K y 2) (d * d)) := by
  unfold VPair.phi VXL.sub
  rw [pw2, SU2CharExp.cN_mul K M M, SU2CharExp.cN_mul K d d]

theorem sum_phi (y : R) (T M : Nat) :
    QBinom.sumN K (fun k => K.add (VPair.phi K y M (CgSplit.dist (2 * k) T))
        (K.neg (VPair.phi K y M (CgSplit.dist (2 * k) (T + 1))))) (T + 1)
      = VXL.AL K (pwR K y 2) T M :=
  QBinom.sumN_ext K _ _ (fun k => by
    show _ = VXL.sub K _ _
    rw [phi_Z, phi_Z]
    rfl) (T + 1)

end VPhiZ

#print axioms VPhiZ.pw2
#print axioms VPhiZ.phi_Z
#print axioms VPhiZ.sum_phi
