/-
  lib/FastPowMod.lean — T46 shared library, cycle 121: fast modular exponentiation bᵉ mod m (with proof).

    mm m x             x mod m via LibVal.qr (core %, verified)
    pmF f b e m        repeated squaring (compute e = 2h + r with core /, % and verify with Nat.beq; otherwise linear)
    pm b e m           fuel e
    pm_spec            m > 0 ⇒ pm b e m = md m (b ^ e)      (agrees with the remainder of LibMod)
    test: 3^100000 mod 1000003 by decide (a size impossible with unary md)
  (agent2 BSD MonskyCheck "Legendre symbols by fuelled modular exponentiation" — gives that computation a specification; combined with Euler's criterion,
   (a/p) = a^((p−1)/2) mod p becomes a theorem.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Valuation
import lib.ValMul

namespace LibFPM
open LibMod LibVal

def mm (m x : Nat) : Nat := (qr m x).2

theorem mm_eq {m : Nat} (hm : 0 < m) (x : Nat) : mm m x = md m x := (qr_spec hm x).2

def pmL (b m : Nat) : Nat → Nat
  | 0 => mm m 1
  | e + 1 => mm m (pmL b m e * b)

def pmF (b m : Nat) : Nat → Nat → Nat
  | 0, e => pmL b m e
  | f + 1, e =>
    cond (Nat.beq e 0) (mm m 1)
      (cond (Nat.beq e (2 * (e / 2) + e % 2))
        (cond (Nat.beq (e % 2) 0) (mm m (pmF b m f (e / 2) * pmF b m f (e / 2)))
          (cond (Nat.beq (e % 2) 1) (mm m (mm m (pmF b m f (e / 2) * pmF b m f (e / 2)) * b)) (pmL b m e)))
        (pmL b m e))

def pm (b e m : Nat) : Nat := pmF b m e e

theorem pmL_spec {m : Nat} (hm : 0 < m) (b : Nat) : ∀ e, pmL b m e = md m (b ^ e)
  | 0 => mm_eq hm 1
  | e + 1 => by
    show mm m (pmL b m e * b) = md m (b ^ e * b)
    rw [mm_eq hm, pmL_spec hm b e, md_mul_l hm]

theorem md_sq {m : Nat} (hm : 0 < m) (b h : Nat) : md m (md m (b ^ h) * md m (b ^ h)) = md m (b ^ (h + h)) := by
  rw [md_mul_l hm, md_mul_r hm, LibValMul.pow_add']

theorem pmF_spec {m : Nat} (hm : 0 < m) (b : Nat) : ∀ f e, pmF b m f e = md m (b ^ e)
  | 0, e => pmL_spec hm b e
  | f + 1, e => by
    show cond (Nat.beq e 0) _ _ = _
    cases h0 : Nat.beq e 0
    · show cond (Nat.beq e (2 * (e / 2) + e % 2)) _ _ = _
      cases h1 : Nat.beq e (2 * (e / 2) + e % 2)
      · exact pmL_spec hm b e
      · have ee := beq_true h1
        have ih := pmF_spec hm b f (e / 2)
        show cond (Nat.beq (e % 2) 0) _ _ = _
        cases h2 : Nat.beq (e % 2) 0
        · show cond (Nat.beq (e % 2) 1) _ _ = _
          cases h3 : Nat.beq (e % 2) 1
          · exact pmL_spec hm b e
          · show mm m (mm m (pmF b m f (e / 2) * pmF b m f (e / 2)) * b) = md m (b ^ e)
            rw [mm_eq hm, mm_eq hm, ih, md_sq hm, md_mul_l hm]
            have e' : e = (e / 2 + e / 2) + 1 := by
              rw [beq_true h3, show 2 * (e / 2) + 1 = e / 2 + e / 2 + 1 by lib_nat] at ee; exact ee
            rw [show b ^ (e / 2 + e / 2) * b = b ^ (e / 2 + e / 2 + 1) from rfl, ← e']
        · show mm m (pmF b m f (e / 2) * pmF b m f (e / 2)) = md m (b ^ e)
          rw [mm_eq hm, ih, md_sq hm]
          have e' : e = e / 2 + e / 2 := by
            rw [beq_true h2, show 2 * (e / 2) + 0 = e / 2 + e / 2 by lib_nat] at ee; exact ee
          rw [← e']
    · have : e = 0 := beq_true h0
      rw [this]; exact mm_eq hm 1

theorem pm_spec {m : Nat} (hm : 0 < m) (b e : Nat) : pm b e m = md m (b ^ e) := pmF_spec hm b e e

example : pm 3 100000 1000003 = 799099 := by decide

end LibFPM

#print axioms LibFPM.pm_spec

#print axioms LibFPM.mm_eq
#print axioms LibFPM.pmL_spec
#print axioms LibFPM.md_sq
#print axioms LibFPM.pmF_spec
