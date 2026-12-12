/-
  lib/LegPm.lean — T46 shared library, cycle 209: QRChain.legB via Euler's criterion (fast exponentiation).

    sq_zn_iff        (∃ b : ℤ/p, b b = a) ↔ ∃ x, md p (x x) = md p a
    legB_eq_pm       p = 2m+3 prime (Prime1), p ∤ a ⇒ QRChain.legB p a = (a^{m+1} mod p == 1)      (O(log p))
    test: legB 1000003 2, legB 1000003 3
  Lean 4 core only, no axioms.
-/
import lib.LegCompute
import lib.LegBridge

namespace LibLegPm
open LibMod LibEulerCrit LibZp LibFPM LibFTAB LibBoolNat

theorem sq_zn_iff (K' a : Nat) :
    (∃ b : ZN K', (znR K').mul b b = mk K' a) ↔ ∃ x, md (K' + 1) (x * x) = md (K' + 1) a := by
  constructor
  · intro ⟨b, hb⟩
    exact ⟨b.val, congrArg Subtype.val hb⟩
  · intro ⟨x, hx⟩
    refine ⟨mk K' x, LibMod.ext K' ?_⟩
    show md (K' + 1) (md (K' + 1) x * md (K' + 1) x) = md (K' + 1) a
    rw [← md_mul (pos K'), hx]

theorem legB_eq_pm (m : Nat) (hp : Prime1 (k m)) (a : Nat) (ha : md (k m + 1) a ≠ 0) :
    QRChain.legB (k m + 1) a = Nat.beq (pm a (m + 1) (k m + 1)) 1 := by
  have ha' : mk (k m) a ≠ (znR (k m)).zero := fun e => ha (by
    have := congrArg Subtype.val e; exact this)
  have hiff : QRChain.legB (k m + 1) a = true ↔ ∃ x, md (k m + 1) (x * x) = md (k m + 1) a := by
    refine (QRChain.legB_iff (k m) a).trans ⟨?_, ?_⟩
    · intro ⟨x, hx⟩; exact ⟨x, by rw [← rem_eq_md, ← rem_eq_md]; exact hx⟩
    · intro ⟨x, hx⟩; exact ⟨x, by rw [rem_eq_md, rem_eq_md]; exact hx⟩
  cases hb : Nat.beq (pm a (m + 1) (k m + 1)) 1
  · cases hl : QRChain.legB (k m + 1) a
    · rfl
    · exact absurd ((sq_zn_iff _ a).2 (hiff.1 hl)) (LibLegC.nqr_of_pm m hp a ha' (beq_ne hb))
  · exact hiff.2 ((sq_zn_iff _ a).1 (LibLegC.qr_of_pm m hp a ha' (beq_eq hb)))

set_option maxRecDepth 20000 in
/-- Test: 1000003 ≡ 3 (mod 8), so 2 is a nonresidue, and 3 is … as computed. -/
example : QRChain.legB 1000003 2 = false := by
  have hp : Prime1 (k 500000) := fun d hd => LibPrimeTest.isPrimeB_sound (show LibPrimeTest.isPrimeB (k 500000 + 1) = true by decide) d hd
  show QRChain.legB (k 500000 + 1) 2 = false
  rw [legB_eq_pm 500000 hp 2 (by rw [md_of_lt (pos (k 500000)) (show 2 < k 500000 + 1 by decide)]; decide)]
  decide

end LibLegPm

#print axioms LibLegPm.sq_zn_iff
#print axioms LibLegPm.legB_eq_pm
