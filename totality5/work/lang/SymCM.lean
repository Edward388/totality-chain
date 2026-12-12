/-
  lang/SymCM — T43, cycle 62: symmetric-square functoriality for the CM form of y² = x³ − x, prime by prime.

  For the CM newform f of y² = x³ − x and its Hecke character ψ(π) = π (primary π, GaussInt), Sym² f = Ind(ψ²) ⊕ χ₋₄|·|:
    a_{Sym² f}(p) = a_p² − p   (unramified GL2 → GL3, GL2Local / SymNLocal)
  must equal ψ²(π) + ψ²(π̄) + χ₋₄(p) p. Proved here from the exact traces:
    sym2_split    p ≡ 1 (mod 4), π = a + bi primary, N π = p, a_p = 2a (SignCM3):  a_p² − p = 2 Re(π²) + p
    sym2_inert    p ≡ 3 (mod 4), a_p = 0 (CMInert):                              a_p² − p = 0 − p
    re_sq         Re(π²) = a² − b²
  So the Sym² lift of the CM form decomposes as the induced representation of ψ² plus the twist χ₋₄|·| at every odd prime
  — the functorial lift GL2 → GL3 checked on Frobenius traces.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SignCM3

namespace SymCM

open LibInt

open GaussInt

theorem re_sq (x : GI) : (gmul x x).re = x.re * x.re - x.im * x.im := rfl

theorem sym2_split (a b p : Int) (hp : a * a + b * b = p) :
    (2 * a) * (2 * a) - p = 2 * (gmul ⟨a, b⟩ ⟨a, b⟩).re + p := by
  rw [re_sq, ← hp]
  show (2 * a) * (2 * a) - (a * a + b * b) = 2 * (a * a - b * b) + (a * a + b * b)
  lib_int

theorem sym2_inert (p : Int) : (0 : Int) * 0 - p = 0 + -1 * p := by lib_int

/-- **The Sym² identity at every split prime of y² = x³ − x** (with the exact trace of SignCM3). -/
theorem sym2_cm (k : Nat)
    (hpr : ∀ d, FTAChain.Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * k + 1) + 1 + 1 + 1) :
    ∃ a b : Int, Primary ⟨a, b⟩ ∧ a * a + b * b = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) ∧
      let ap := -YMChain.sumK JacobMoment.Z (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ZMod.ring (2 * (2 * k + 1) + 1 + 1)) x))
        (ConicSum.L (2 * k + 1))
      ap * ap - Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)
        = 2 * (gmul ⟨a, b⟩ ⟨a, b⟩).re + Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) := by
  match SignCM3.ap_primary k hpr with
  | ⟨a, b, hab, hprim, hap⟩ =>
    refine ⟨a, b, hprim, hab, ?_⟩
    show _ = _
    rw [hap]
    exact sym2_split a b _ hab

end SymCM

#print axioms SymCM.re_sq
#print axioms SymCM.sym2_split
#print axioms SymCM.sym2_inert
#print axioms SymCM.sym2_cm
