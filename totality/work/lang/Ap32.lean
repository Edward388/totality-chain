/-
  lang/Ap32 — T47, cycle 566: **a_p(y² = x³ − x) = [q^p] η(4z)²η(8z)² at every odd prime p** (32a, all p, not only p < 200).

    etaC n          the coefficient of qⁿ in η(4z)²η(8z)² (in ℤ[q]/(q^(n+1)))
    etaC_c          etaC n = Re c_n                                   (Hecke32.eta32_hecke)
    ap32_split      p = 4k + 5 prime: etaC p = −Σ_x χ(x³ − x) = a_p   (HeckePrime.c_p, SignCM3.ap_primary)
    etaC_inert      p = 4r + 3 prime: etaC p = 0                       (HeckeInert.c_odd; a_p = 0 is CMInert.char_sum_cm)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Hecke32
import lang.SignCM3
import lang.HeckeInert

namespace Hecke32

open FTAChain

def etaC (n : Nat) : Int :=
  Trunc.nth Z (n + 1) ((Trunc.TR Z (n + 1)).mul (Trunc.qe Z (n + 1)) ((Trunc.TR Z (n + 1)).mul
    ((Trunc.TR Z (n + 1)).mul (QBinom.pp (Trunc.TR Z (n + 1)) (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4) (n + 1))
      (QBinom.pp (Trunc.TR Z (n + 1)) (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4) (n + 1)))
    ((Trunc.TR Z (n + 1)).mul
      (QBinom.pp (Trunc.TR Z (n + 1)) ((Trunc.TR Z (n + 1)).mul (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)
        (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)) (n + 1))
      (QBinom.pp (Trunc.TR Z (n + 1)) ((Trunc.TR Z (n + 1)).mul (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)
        (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)) (n + 1))))) n

theorem etaC_c (n : Nat) : etaC n = (HeckeMult.c n).1 := eta32_hecke n

/-- **32a at every split prime**: the eta coefficient is a_p = −Σ_x χ(x³ − x). -/
theorem ap32_split (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    etaC (2 * (2 * k + 1) + 1 + 1 + 1) =
      -YMChain.sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ZMod.ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)) := by
  obtain ⟨a, b, hab, hP, hS⟩ := SignCM3.ap_primary k hpr
  rw [etaC_c, HeckePrime.c_p (2 * (2 * k + 1) + 1) hpr a b hab hP]
  exact hS.symm

/-- **32a at every inert prime**: the eta coefficient is 0 (and a_p = 0 by CMInert.char_sum_cm). -/
theorem etaC_inert (r : Nat) (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * r) + 1 + 1 + 1) :
    etaC (2 * (2 * r) + 1 + 1 + 1) = 0 := by
  have h := HeckeInert.c_odd r hq 0
  rw [show (2 * (2 * r) + 1 + 1 + 1) ^ (2 * 0 + 1) = 2 * (2 * r) + 1 + 1 + 1 from Nat.one_mul _] at h
  rw [etaC_c, h]; rfl

end Hecke32

#print axioms Hecke32.etaC_c
#print axioms Hecke32.ap32_split
#print axioms Hecke32.etaC_inert
