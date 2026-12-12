/-
  lib/JacobiPrimary.lean — T46 shared library (G1689): primary Jacobi sums. For p ≡ 1 (mod ℓ) (ℓ = n + 2 prime ≠ p, n ≥ 1)
  there is a unique k < ℓ such that ζ^k·J ≡ c (mod π²) with c ∈ ℤ, where J is the Jacobi sum of jacobi_exist.

    neg_one_digit  α = −1 + π·B ⇒ ℓ ∤ (coefficient sum of α)
    jacobi_primary ∃ J, J·σ_{−1}J = p ∧ ∃ k < ℓ, ∃ c R, ζ^k J = c + π²R
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimaryUnique
import lib.JacobiSplit

namespace LibJacobiPrimary
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit LibZp

variable (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

include hn hl in
/-- **α ≡ −1 (mod π) ⇒ ℓ ∤ Σ a_i.** -/
theorem neg_one_digit (α B : TP Int n)
    (hB : α = (phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul (LibNormOneMinus.oneSubT n) B)) :
    ∀ q : Int, sum (toSemi LibInt.intR) (coeff LibInt.intR n α) (rng (n + 1)) ≠ LibInt.intR.mul q (Int.ofNat (n + 2)) := fun q hq => by
  obtain ⟨β, hβ⟩ := LibPiAdic.pi_digit n hn hl α
  rw [hq] at hβ
  obtain ⟨E, hE⟩ := LibPiAdic.int_pi n hn hl q
  generalize hP : LibNormOneMinus.oneSubT n = P at hB hβ hE
  refine LibPiPrime.pi_not_unit n hn hl ((phiR n).add ((phiR n).add B ((phiR n).neg β)) ((phiR n).neg ((phiR n).mul (pw (phiR n) P n) E))) ?_
  rw [hP]
  rw [show pw (phiR n) P (n + 1) = (phiR n).mul (pw (phiR n) P n) P from rfl] at hE
  generalize pw (phiR n) P n = X at hE ⊢
  have key : (phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul P B)
      = (phiR n).add ((phiR n).mul ((phiR n).mul X P) E) ((phiR n).mul P β) := by rw [← hB, hβ, hE]
  rw [show (phiR n).mul P ((phiR n).add ((phiR n).add B ((phiR n).neg β)) ((phiR n).neg ((phiR n).mul X E)))
      = (phiR n).add (phiR n).one ((phiR n).add ((phiR n).add ((phiR n).neg (phiR n).one) ((phiR n).mul P B))
          ((phiR n).neg ((phiR n).add ((phiR n).mul ((phiR n).mul X P) E) ((phiR n).mul P β)))) by lib_ring, key]
  lib_ring

variable (m : Nat) (hp : Prime1 (k m)) (hne : k m + 1 ≠ n + 2) (M : Nat) (hM : k m = (n + 2) * M)

include hn hl hp hne hM in
/-- **Primary Jacobi sum.** -/
theorem jacobi_primary : ∃ J : TP Int n,
    (phiR n).mul J (sig n (n + 1) J) = mono LibInt.intR n 0 (Int.ofNat (k m + 1)) ∧
    ∃ kk : Nat, kk < n + 2 ∧ ∃ c : Int, ∃ R : TP Int n,
      (phiR n).mul (pw (phiR n) (tt LibInt.intR n) kk) J
        = (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R) := by
  obtain ⟨J, hJ, _, B, hB⟩ := LibJacobiSplit.jacobi_exist n m hn hl hp hne M hM
  obtain ⟨kk, hkk, R, hR⟩ := LibPrimaryExist.primary_exist n hn hl J (neg_one_digit n hn hl J B hB)
  exact ⟨J, hJ, kk, hkk, _, R, hR⟩

end LibJacobiPrimary

#print axioms LibJacobiPrimary.neg_one_digit
#print axioms LibJacobiPrimary.jacobi_primary
