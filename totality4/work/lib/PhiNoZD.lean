/-
  lib/PhiNoZD.lean — T46 shared library (G1669): ℤ[ζ_ℓ] as a DetChain integral domain, ready for the generic
  character-sum tools (e.g. LibJacobiNorm.jacobi_norm with values in ℤ[ζ_ℓ]) (ℓ = n + 2 prime, n ≥ 1).

    decTP         decidable equality on TP Int N
    phi_nozd      NoZD (phiR n)
    castN_ne      m ≠ 0 ⇒ castN m ≠ 0 in ℤ[ζ_ℓ]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiDomain
import lib.GaussStar

namespace LibPhiNoZD
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed

def decTP : (N : Nat) → DecidableEq (TP Int N)
  | 0 => fun a b => Int.decEq a b
  | N + 1 => fun a b =>
    match a, b with
    | (x, y), (x', y') =>
      match Int.decEq x x', decTP N y y' with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
      | isTrue _, isFalse h2 => isFalse (fun h => h2 (congrArg Prod.snd h))

variable (n : Nat)

/-- **ℤ[ζ_ℓ] has no zero divisors (DetChain form).** -/
theorem phi_nozd (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) : NoZD (phiR n) := fun a b h =>
  match decTP n a (phiR n).zero with
  | isTrue ha => Or.inl ha
  | isFalse ha => Or.inr (LibPhiDomain.phi_domain n hn hl a b h ha)

theorem castN_ne (m : Nat) (hm : m ≠ 0) : castN (phiR n) m ≠ (phiR n).zero := fun h => by
  rw [LibValOneMinus.castN_phi] at h
  have e := LibGaussStar.mono_inj n _ _ (h.trans (LibASFrob.mono0_zeroQ LibInt.intR n (phig n) (phig_supp n)).symm)
  exact hm (Int.ofNat.inj e)

end LibPhiNoZD

#print axioms LibPhiNoZD.decTP
#print axioms LibPhiNoZD.phi_nozd
#print axioms LibPhiNoZD.castN_ne
