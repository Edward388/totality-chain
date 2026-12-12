/-
  lib/GalMul.lean — T46 shared library (G1649): σ_a and products in ℤ[ζ_ℓ] (ℓ = n + 2 prime, n ≥ 1, ab = 1 + qℓ).

    tr_sig_mul    Tr(σ_a A · σ_a B) = Tr(A·B)
    norm_sig_sq   N(A · σ_a A) = N(A)²
    norm_rel      N(A · σ_{−1} A) = N(A)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TrClosed

namespace LibGalMul
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibTracePhi LibNormPhi

variable (n : Nat)

theorem tr_sig_mul (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A B : TP Int n) :
    trP n ((phiR n).mul (sig n a A) (sig n a B)) = trP n ((phiR n).mul A B) := by
  rw [← (sig_hom n hn a b q hab).2.2.2]
  exact LibTraceGal.trace_gal n hn hl a b q hab _

theorem norm_sig_sq (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (A : TP Int n) :
    nP n ((phiR n).mul A (sig n a A)) = LibInt.intR.mul (nP n A) (nP n A) := by
  rw [nP_mul n hn, LibNormGal.norm_gal n hn a b q hab]

theorem norm_rel (hn : 1 ≤ n) (A : TP Int n) :
    nP n ((phiR n).mul A (sig n (n + 1) A)) = LibInt.intR.mul (nP n A) (nP n A) :=
  norm_sig_sq n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n) A

end LibGalMul

#print axioms LibGalMul.tr_sig_mul
#print axioms LibGalMul.norm_sig_sq
#print axioms LibGalMul.norm_rel
