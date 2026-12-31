/-
  lib/QR5.lean — T46 shared library, cycle 198: agent1's blocked step — (5/q) = 1 ⇒ q ≡ ±1 (mod 5), via QRChain.qr_law_iff.

    par_double      par (g + g) = false
    sq_mod5         rem 5 (x x) ∈ {0, 1, 4}         (FTABridge.rem_eq_md + md_mul, five cases by decide)
    five_square_mod q = 2g + 1 prime, q ≠ 5, 5 a square mod q ⇒ rem 5 q = 1 ∨ rem 5 q = 4
  (agent1 LANGLANDS cycle 136: "evaluating FTAChain.rem … kernel deterministic timeout, and the primality of 5 in QRChain's
   Pr form needed a long case analysis" — both via FTABridge.)
  Lean 4 core only, no axioms.
-/
import lib.FTABridge
import QRChain
import lib.Burnside

namespace LibQR5
open LibMod LibFTAB

theorem par_double : ∀ g, QRChain.par (g + g) = false
  | 0 => rfl
  | g + 1 => by
    show QRChain.par (g + 1 + (g + 1)) = false
    rw [show g + 1 + (g + 1) = (g + g) + 1 + 1 by lib_nat]
    show (!(!QRChain.par (g + g))) = false
    rw [par_double g]; rfl

theorem sq_mod5 (x : Nat) : FTAChain.rem 5 (x * x) = 0 ∨ FTAChain.rem 5 (x * x) = 1 ∨ FTAChain.rem 5 (x * x) = 4 := by
  rw [show (5 : Nat) = 4 + 1 from rfl, rem_eq_md, md_mul (Nat.succ_le_succ (Nat.zero_le 4))]
  have hr := md_lt (Nat.succ_le_succ (Nat.zero_le 4)) x
  generalize md (4 + 1) x = r at hr
  have : ∀ r, r < 5 → (md 5 (r * r) = 0 ∨ md 5 (r * r) = 1 ∨ md 5 (r * r) = 4) := by decide
  exact this r hr

theorem five_square_mod (g : Nat) (hq : FTAChain.Pr (g + g + 1)) (hne : 2 ≠ g)
    (h5 : ∃ y, FTAChain.rem (g + g + 1) (y * y) = FTAChain.rem (g + g + 1) (2 + 2 + 1)) :
    FTAChain.rem 5 (g + g + 1) = 1 ∨ FTAChain.rem 5 (g + g + 1) = 4 := by
  have hp : FTAChain.Pr (2 + 2 + 1) := pr_of_isPrimeB (by decide)
  have hpar : QRChain.par (2 * g) = false := by rw [show 2 * g = g + g by lib_nat]; exact par_double g
  have key := (QRChain.qr_law_iff 2 g hp hq hne).2 hpar
  obtain ⟨x, hx⟩ := key.2 h5
  have hx' : FTAChain.rem 5 (x * x) = FTAChain.rem 5 (g + g + 1) := hx
  rcases sq_mod5 x with h0 | h1 | h4
  · -- rem 5 q = 0 ⇒ 5 ∣ q ⇒ q = 5 ⇒ g = 2
    exfalso
    rw [h0] at hx'
    have hmd : md 5 (g + g + 1) = 0 := by
      rw [show (5 : Nat) = 4 + 1 from rfl, ← rem_eq_md]; exact hx'.symm
    have hd : 5 ∣ g + g + 1 := dvd_of_md_zero hmd
    obtain ⟨c, hc⟩ := hd
    cases hq.2 5 ⟨c, by rw [hc]; lib_nat⟩ with
    | inl e => exact absurd e (by decide)
    | inr e =>
      apply hne
      have : g + g = 2 + 2 := Nat.succ.inj e.symm
      exact (LibBurnside.nat_cancel (show 0 < 2 by decide) g 2 (by rw [show g * 2 = g + g by lib_nat, this])).symm
  · exact Or.inl (hx' ▸ h1)
  · exact Or.inr (hx' ▸ h4)

end LibQR5

#print axioms LibQR5.sq_mod5
#print axioms LibQR5.five_square_mod

#print axioms LibQR5.par_double
