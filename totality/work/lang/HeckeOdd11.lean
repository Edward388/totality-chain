/-
  lang/HeckeOdd11 — T51 / G4 (b2), (E1b uniform) at every odd prime: **the Hecke relation of η(z)²η(11z)² at every
  prime p = 2m + 3 ≠ 11**:
    a(p · pM) + p a(M) = a(p) a(pM)   for every M,
    a(p N) = a(p) a(N)                 for every N prime to p.
  lang/Dich11.dichotomy: −11 is a square mod p (then p = N π, lang/Dich11.split_norm, and lang/SplitHecke11) or p is
  inert (then χ_p(−11) = −1 by lang/ChiBridge, and lang/InertHecke11).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SplitHecke11
import lang.ChiBridge

namespace HeckeOdd11

open FTAChain ZMod YMChain FiniteRecChain
open Iso11T2z (a)

variable (m : Nat)

theorem chi_inert (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) (hin : Dich11.Inert (2 * m + 1 + 1 + 1)) :
    QChar.chi m ((ring (2 * m + 1 + 1)).neg (CountP.eleven m)) = -1 :=
  (ChiBridge.chi_bridge m hpr h11).trans (FiniteRecChain.ite_neg' _ _ (Dich11.not_res _ hin))

/-- **the Hecke relation at every prime p ≠ 2, 11.** -/
theorem hecke_odd (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1)
    (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) :
    (∀ M : Nat, a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) + ((2 * m + 1 + 1 + 1 : Nat) : Int) * a M
        = a (2 * m + 1 + 1 + 1) * a ((2 * m + 1 + 1 + 1) * M)) ∧
    (∀ N : Nat, (∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) →
        a ((2 * m + 1 + 1 + 1) * N) = a (2 * m + 1 + 1 + 1) * a N) := by
  rcases Dich11.dichotomy (2 * m + 1 + 1 + 1) h11 with hres | hin
  · obtain ⟨x, y, hxy⟩ := Dich11.split_norm m hpr hres
    exact SplitHecke11.split_hecke m hpr (fun e => h11 (by rw [e]; rfl)) (x, y) hxy
  · exact InertHecke11.inert_hecke m hpr (chi_inert m hpr h11 hin)

end HeckeOdd11

#print axioms HeckeOdd11.chi_inert
#print axioms HeckeOdd11.hecke_odd
