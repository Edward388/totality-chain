/-
  lib/QRAnti.lean — T46 shared library, cycle 203: if p ≡ q ≡ 3 (mod 4), then (p/q) and (q/p) are opposite.

    par_odd          par (a + a + 1) = true
    anti             p = 2(2a+1)+1, q = 2(2b+1)+1 prime, p ≠ q ⇒ ¬ ((p/q) = 1 ↔ (q/p) = 1)
    anti_sqB         same hypotheses ⇒ ((q/p) = 1 ↔ sqB q (p mod q) = false)     (decidable via sqB)
  Lean 4 core only, no axioms.
-/
import lib.SqResB

namespace LibQRAnti
open LibFTAB LibQR5 LibSqResB

theorem par_odd (a : Nat) : QRChain.par (a + a + 1) = true := by
  show (!QRChain.par (a + a)) = true; rw [QRChain.par_double]; rfl

abbrev Sq (p n : Nat) : Prop := ∃ x, FTAChain.rem p (x * x) = FTAChain.rem p n

theorem anti (a b : Nat) (hp : FTAChain.Pr ((a + a + 1) + (a + a + 1) + 1)) (hq : FTAChain.Pr ((b + b + 1) + (b + b + 1) + 1))
    (hne : a + a + 1 ≠ b + b + 1) :
    ¬ (Sq ((a + a + 1) + (a + a + 1) + 1) ((b + b + 1) + (b + b + 1) + 1) ↔
       Sq ((b + b + 1) + (b + b + 1) + 1) ((a + a + 1) + (a + a + 1) + 1)) := by
  intro h
  have e := (QRChain.qr_law_iff (a + a + 1) (b + b + 1) hp hq hne).1 h
  rw [QRChain.par_mul, par_odd, par_odd] at e
  exact Bool.noConfusion e

theorem anti_sqB (a b : Nat) (hp : FTAChain.Pr ((a + a + 1) + (a + a + 1) + 1)) (hq : FTAChain.Pr ((b + b + 1) + (b + b + 1) + 1))
    (hne : a + a + 1 ≠ b + b + 1) :
    Sq ((b + b + 1) + (b + b + 1) + 1) ((a + a + 1) + (a + a + 1) + 1) ↔
      sqB ((a + a + 1) + (a + a + 1) + 1) (FTAChain.rem ((a + a + 1) + (a + a + 1) + 1) ((b + b + 1) + (b + b + 1) + 1)) = false := by
  have hA := sqB_iff ((a + a + 1) + (a + a + 1)) ((b + b + 1) + (b + b + 1) + 1)
  have hn := anti a b hp hq hne
  constructor
  · intro hB
    cases hc : sqB ((a + a + 1) + (a + a + 1) + 1) (FTAChain.rem ((a + a + 1) + (a + a + 1) + 1) ((b + b + 1) + (b + b + 1) + 1))
    · rfl
    · exact absurd ⟨fun _ => hB, fun _ => hA.1 hc⟩ hn
  · intro hc
    -- A is false, so from ¬(A ↔ B) get B: via the decision procedure for B
    have hB := sqB_iff ((b + b + 1) + (b + b + 1)) ((a + a + 1) + (a + a + 1) + 1)
    cases hd : sqB ((b + b + 1) + (b + b + 1) + 1) (FTAChain.rem ((b + b + 1) + (b + b + 1) + 1) ((a + a + 1) + (a + a + 1) + 1))
    · exfalso; apply hn
      exact ⟨fun hA' => by rw [hA.2 hA'] at hc; exact Bool.noConfusion hc,
             fun hB' => by rw [hB.2 hB'] at hd; exact Bool.noConfusion hd⟩
    · exact hB.1 hd

end LibQRAnti

#print axioms LibQRAnti.anti
#print axioms LibQRAnti.anti_sqB

#print axioms LibQRAnti.par_odd
