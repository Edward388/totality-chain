/-
  lib/NormJacobi.lean — T46 shared library (G1674): when χ̄ = σ_{−1}∘χ and λ̄ = σ_{−1}∘λ, the Jacobi sum J = J(χ,λ) ∈ ℤ[ζ_ℓ]
  satisfies J·σ_{−1}(J) = p and N(J) = ±p^((ℓ−1)/2) (p = k m + 1 prime ≠ ℓ = n + 2 prime, n ≥ 1).

    J_conj        J(χ̄,λ̄) = σ_{−1}(J(χ,λ))
    J_rel         J·σ_{−1}J = p
    norm_jacobi   N(J) = p^j ∨ N(J) = −p^j   (ℓ − 1 = 2j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiPhi
import lib.GaussNormExact
import lib.GalMul
import lib.PiAdic

namespace LibNormJacobi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibMod LibGaussJacobi LibLegSum

variable (n : Nat)

theorem J_conj (hn : 1 ≤ n) (m : Nat) (χ l : ZN (LibEulerCrit.k m) → TP Int n) :
    J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) (fun x => sig n (n + 1) (χ x)) (fun x => sig n (n + 1) (l x))
      = sig n (n + 1) (J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) χ l) :=
  (LibJacobiPhi.red_J _ _ _ _ _ (sig_hom n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)) χ l).symm

/-- **N(J) = ±p^((ℓ−1)/2).** -/
theorem norm_jacobi (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (hne : LibEulerCrit.k m + 1 ≠ n + 2) (χ l : ZN (LibEulerCrit.k m) → TP Int n)
    (hχ : ∀ x y, χ ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (χ x) (χ y))
    (hl' : ∀ x y, l ((znR (LibEulerCrit.k m)).mul x y) = (phiR n).mul (l x) (l y))
    (hχ0 : χ (znR (LibEulerCrit.k m)).zero = (phiR n).zero)
    (hl0 : l (znR (LibEulerCrit.k m)).zero = (phiR n).zero)
    (iχ : ∀ x, x ≠ (znR (LibEulerCrit.k m)).zero → (phiR n).mul (χ x) (sig n (n + 1) (χ x)) = (phiR n).one)
    (il : ∀ x, x ≠ (znR (LibEulerCrit.k m)).zero → (phiR n).mul (l x) (sig n (n + 1) (l x)) = (phiR n).one)
    (sχb : sum (toSemi (phiR n)) (fun x => sig n (n + 1) (χ x)) (allZN m) = (phiR n).zero)
    (slb : sum (toSemi (phiR n)) (fun x => sig n (n + 1) (l x)) (allZN m) = (phiR n).zero)
    (s1 : sum (toSemi (phiR n)) (fun x => (phiR n).mul (χ x) (l x)) (allZN m) = (phiR n).zero)
    (s2 : sum (toSemi (phiR n)) (fun x => (phiR n).mul (sig n (n + 1) (χ x)) (sig n (n + 1) (l x))) (allZN m) = (phiR n).zero)
    (j : Nat) (hj : n + 1 = 2 * j) :
    nP n (J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) χ l) = pw LibInt.intR (Int.ofNat (LibEulerCrit.k m + 1)) j ∨
      nP n (J (znR (LibEulerCrit.k m)) (phiR n) (allZN m) χ l) = LibInt.intR.neg (pw LibInt.intR (Int.ofNat (LibEulerCrit.k m + 1)) j) := by
  have hs := sig_hom n hn (n + 1) (n + 1) n (LibTrForm.hab_m1 n)
  have hr := LibJacobiPhi.jacobi_phi n hn hl m hp hne χ (fun x => sig n (n + 1) (χ x)) l (fun x => sig n (n + 1) (l x))
    hχ (fun x y => by show sig n (n + 1) (χ _) = _; rw [hχ, hs.2.2.2]) hl' (fun x y => by show sig n (n + 1) (l _) = _; rw [hl', hs.2.2.2])
    hχ0 (by show sig n (n + 1) (χ _) = _; rw [hχ0, hs.1]) hl0 iχ il sχb slb s1 s2
  rw [J_conj n hn m χ l, LibJacobiPhi.sum_one_len, LibJac.len_allZN, LibValOneMinus.castN_phi] at hr
  have hN := congrArg (nP n) hr
  rw [LibGalMul.norm_rel n hn, LibGaussStar.norm_const n hn hl, hj, LibGaussNormExact.pw_two_mul] at hN
  exact LibGaussNormExact.sq_eq_sq _ _ hN

end LibNormJacobi

#print axioms LibNormJacobi.J_conj
#print axioms LibNormJacobi.norm_jacobi
