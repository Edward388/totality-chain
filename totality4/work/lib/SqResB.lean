/-
  lib/SqResB.lean — T46 shared library, cycle 202: a "square mod p" decider and statements in FTAChain.rem form.

    sqB p r            ∃ x < p, (x² mod p) = r  computed with the fast remainder (LibVal.qr)
    sqB_iff            p ≥ 1 ⇒ (sqB p (rem p n) = true ↔ ∃ x, rem p (x x) = rem p n)    (FTAChain.rem)
    sym_iff_sqB        p = 4a+1 prime, q = 2g+1 prime, p ≠ q ⇒ ((p/q) = 1 ↔ sqB p (rem p q) = true)
    test: quadratic residues of p = 13 are {1, 3, 4, 9, 10, 12}
  Lean 4 core only, no axioms.
-/
import lib.QRSym
import lib.RangeB
import lib.BoolNat

namespace LibSqResB
open LibMod LibFTAB LibRangeB LibBoolNat

def sqB (p r : Nat) : Bool := anyR (fun x => Nat.beq (LibVal.qr p (x * x)).2 r) p

theorem sqB_iff (m n : Nat) :
    sqB (m + 1) (FTAChain.rem (m + 1) n) = true ↔ ∃ x, FTAChain.rem (m + 1) (x * x) = FTAChain.rem (m + 1) n := by
  have h1 : 0 < m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  have hq : ∀ k, (LibVal.qr (m + 1) k).2 = md (m + 1) k := fun k => (LibVal.qr_spec h1 k).2
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := anyR_spec _ _ h
    refine ⟨x, ?_⟩
    rw [rem_eq_md, ← hq]; exact beq_eq hx
  · intro ⟨x, hx⟩
    apply anyR_of _ _ (md (m + 1) x) (md_lt h1 x)
    show Nat.beq _ _ = true
    rw [hq, ← md_mul h1, ← rem_eq_md, hx]
    exact LibMod.beq_self _

theorem sym_iff_sqB (a g : Nat) (hp : FTAChain.Pr (a + a + (a + a) + 1)) (hq : FTAChain.Pr (g + g + 1)) (hne : a + a ≠ g) :
    (∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (a + a + (a + a) + 1)) ↔
      sqB (a + a + (a + a) + 1) (FTAChain.rem (a + a + (a + a) + 1) (g + g + 1)) = true :=
  ((LibQRSym.sym_of_even a g hp hq hne).symm).trans (sqB_iff _ _).symm

example : sqB 13 1 = true ∧ sqB 13 3 = true ∧ sqB 13 4 = true ∧ sqB 13 9 = true ∧ sqB 13 10 = true ∧ sqB 13 12 = true ∧
    sqB 13 2 = false ∧ sqB 13 5 = false ∧ sqB 13 6 = false ∧ sqB 13 7 = false ∧ sqB 13 8 = false ∧ sqB 13 11 = false := by decide

end LibSqResB

#print axioms LibSqResB.sqB_iff
#print axioms LibSqResB.sym_iff_sqB
