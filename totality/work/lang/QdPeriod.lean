/-
  lang/QdPeriod — the coefficient t_p = (d/p) of MatchQd is a Dirichlet character mod 4d for d ≥ 1 (P1h): for odd
  primes p, p' ∤ d with p' ≡ p (mod 4d), tQd d p' = tQd d p (QuadAll.leg_period); the residue redP d p used by
  MatchQd has the same Legendre symbol as d (legB_rem, rem_add_mul).
    chi_red      (redP n p / p) = (n/p)
    tQd_period   p' ≡ p (mod 4n) ⇒ t_(p') = t_p
  Lean 4 core plus lang/MatchQd, lang/QuadAll; proofs by hand, no axioms.
-/
import lang.MatchQd
import lang.QuadAll

namespace QdPeriod

open FTAChain QRChain CycChi MatchQd

/-- (redP n p / p) = (n/p). -/
theorem chi_red (m n : Nat) : chiQ (m + 1 + 1) (redP (Int.ofNat n) (m + 1 + 1)) = chiQ (m + 1 + 1) n :=
  match ZMod.md_spec (m + 1) n with
  | ⟨q, hq⟩ => by
    show bchi (legB (m + 1 + 1) (ZMod.md (m + 1) n)) = bchi (legB (m + 1 + 1) n)
    rw [← legB_rem (m + 1) (ZMod.md (m + 1) n), ← legB_rem (m + 1) n,
      ← rem_add_mul (m + 1) (ZMod.md (m + 1) n) q,
      ← (hq.trans (by lib_nat : ZMod.md (m + 1) n + q * (m + 1 + 1) = q * (m + 1 + 1) + ZMod.md (m + 1) n))]

/-- **(n/p) is a Dirichlet character mod 4n**: p' ≡ p (mod 4n) ⇒ t_(p') = t_p. -/
theorem tQd_period (n : Nat) (hn : 1 ≤ n) (m m' h h' k : Nat) (hm : m + 1 + 1 = h + h + 1)
    (hm' : m' + 1 + 1 = h' + h' + 1) (hp : Pr (h + h + 1)) (hp' : Pr (h' + h' + 1))
    (ha : ¬ Dv (h + h + 1) n) (ha' : ¬ Dv (h' + h' + 1) n) (e : h' + h' + 1 = h + h + 1 + 4 * n * k) :
    tQd (Int.ofNat n) (m' + 1 + 1) 1 = tQd (Int.ofNat n) (m + 1 + 1) 1 := by
  show chiQ (m' + 1 + 1) (redP (Int.ofNat n) (m' + 1 + 1)) = chiQ (m + 1 + 1) (redP (Int.ofNat n) (m + 1 + 1))
  rw [chi_red, chi_red]
  show bchi (legB (m' + 1 + 1) n) = bchi (legB (m + 1 + 1) n)
  rw [hm, hm', QuadAll.leg_period n n (Nat.le_refl n) hn h h' k hp hp' ha ha' e]

end QdPeriod

#print axioms QdPeriod.chi_red
#print axioms QdPeriod.tQd_period
