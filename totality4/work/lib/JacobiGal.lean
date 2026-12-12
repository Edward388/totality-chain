/-
  lib/JacobiGal.lean — T46 shared library (G1706, G1707): Galois action on Jacobi sums of order ℓ characters
  (p = k m + 1 prime, ℓ = n + 2 prime, ℓ ∣ p − 1, n ≥ 1, χ_a(x) = ζ^(a·log_g x)).

    sig_chiA      σ_a(χ_b(x)) = χ_(ab)(x)
    sig_jacobi    σ_a J(χ_b, χ_c) = J(χ_(ab), χ_(ac))
    jacobi_ne_zero J(χ_a, χ_b) ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiEps
import lib.JacobiPhi
import lib.IndChar
import lib.PiPrime

namespace LibJacobiGal
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit
  LibZp LibLegSum LibGaussJacobi LibIndChar

variable (n m : Nat) (hn : 1 ≤ n)

include hn in
/-- **σ_a(χ_b(x)) = χ_(ab)(x).** -/
theorem sig_chiA (a a' q : Nat) (hab : a * a' = 1 + q * (n + 2)) (b : Nat) (g x : ZN (k m)) :
    sig n a (chiA n m b g x) = chiA n m (a * b) g x := by
  have hh := sig_hom n hn a a' q hab
  cases decZN (k m) x (znR (k m)).zero with
  | isTrue hx => rw [hx, chiA_zero, chiA_zero]; exact hh.1
  | isFalse hx =>
    rw [chiA_val n m b g x hx, chiA_val n m (a * b) g x hx, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hh, sig_t n hn,
      LibEuler.pw_mul_r, LibEuler.pw_mul_r, LibEuler.pw_mul_r]

include hn in
/-- **σ_a J(χ_b, χ_c) = J(χ_(ab), χ_(ac)).** -/
theorem sig_jacobi (a a' q : Nat) (hab : a * a' = 1 + q * (n + 2)) (b c : Nat) (g : ZN (k m)) :
    sig n a (J (znR (k m)) (phiR n) (allZN m) (chiA n m b g) (chiA n m c g))
      = J (znR (k m)) (phiR n) (allZN m) (chiA n m (a * b) g) (chiA n m (a * c) g) := by
  rw [LibJacobiPhi.red_J _ _ _ _ _ (sig_hom n hn a a' q hab)]
  unfold J
  exact sum_ext (toSemi (phiR n)) _ _ (fun x => by
    show (phiR n).mul (sig n a (chiA n m b g x)) (sig n a (chiA n m c g _)) = _
    rw [sig_chiA n m hn a a' q hab, sig_chiA n m hn a a' q hab]) _

include hn in
/-- **J(χ_a, χ_b) ≠ 0.** -/
theorem jacobi_ne_zero (hl : LibPrimePow.Prime (n + 2)) (M : Nat) (hM : k m = (n + 2) * M) (a b : Nat) (g : ZN (k m)) :
    J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g) ≠ (phiR n).zero := fun h0 => by
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  obtain ⟨B, hB⟩ := LibJacobiEps.jacobi_eps n hn G hpG m (chiA n m a g) (chiA n m b g)
    (fun y => a * LibDLog.dlog (znR (k m)) g (k m) y) (fun y => b * LibDLog.dlog (znR (k m)) g (k m) y)
    (chiA_zero n m a g) (chiA_zero n m b g) (fun x hx => chiA_val n m a g x hx) (fun x hx => chiA_val n m b g x hx) M hM
  rw [h0] at hB
  refine LibPiPrime.pi_not_unit n hn hl B ?_
  have e : (phiR n).mul (LibNormOneMinus.oneSubT n) B
      = (phiR n).add ((phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul (LibNormOneMinus.oneSubT n) B)) (phiR n).one := by
    generalize (phiR n).mul (LibNormOneMinus.oneSubT n) B = X; lib_ring
  rw [e, ← hB]; lib_ring

end LibJacobiGal

#print axioms LibJacobiGal.sig_chiA
#print axioms LibJacobiGal.sig_jacobi
#print axioms LibJacobiGal.jacobi_ne_zero
