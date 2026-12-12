/-
  lib/JacSig.lean — T46 shared library (G1860–G1861): Galois action on the index characters χ_a(x) = ζ^(a·log x)
  and on Jacobi sums with values in ℤ[ζ_ℓ] (ℓ = n + 2, σ_b : ζ ↦ ζ^b with b invertible mod ℓ).

    chiA_sig     σ_b(χ_a(x)) = χ_(ab)(x)
    jac_sig      σ_b J(χ_a, χ_c) = J(χ_(ab), χ_(cb))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacCong
import lib.JacobiFull

namespace LibJacSig
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit LibZp

variable (n m : Nat) (hn : 1 ≤ n) (b b' q : Nat) (hbb : b * b' = 1 + q * (n + 2))

include hn hbb in
theorem chiA_sig (a : Nat) (g x : ZN (k m)) : sig n b (LibIndChar.chiA n m a g x) = LibIndChar.chiA n m (a * b) g x := by
  have hs := sig_hom n hn b b' q hbb
  cases decZN (k m) x (znR (k m)).zero with
  | isTrue hx => rw [hx, LibIndChar.chiA_zero, LibIndChar.chiA_zero, hs.1]
  | isFalse hx =>
    rw [LibIndChar.chiA_val n m a g x hx, LibIndChar.chiA_val n m (a * b) g x hx, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hs,
      sig_t n hn b, ← LibEuler.pw_mul_r, show b * (a * LibDLog.dlog (znR (k m)) g (k m) x)
        = a * b * LibDLog.dlog (znR (k m)) g (k m) x by lib_nat]

include hn hbb in
/-- **σ_b J(χ_a, χ_c) = J(χ_ab, χ_cb).** -/
theorem jac_sig (a c : Nat) (g : ZN (k m)) :
    sig n b (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m c g))
      = LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m (a * b) g) (LibIndChar.chiA n m (c * b) g) := by
  have hs := sig_hom n hn b b' q hbb
  rw [LibJacobiPhi.red_J (znR (k m)) (phiR n) (phiR n) (LibLegSum.allZN m) _ hs]
  unfold LibGaussJacobi.J
  exact sum_ext (toSemi (phiR n)) _ _ (fun x => by
    show (phiR n).mul (sig n b (LibIndChar.chiA n m a g x)) (sig n b (LibIndChar.chiA n m c g _)) = _
    rw [chiA_sig n m hn b b' q hbb a g x, chiA_sig n m hn b b' q hbb c g]) _

end LibJacSig

#print axioms LibJacSig.chiA_sig
#print axioms LibJacSig.jac_sig
