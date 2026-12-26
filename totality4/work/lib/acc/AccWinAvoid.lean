/-
  lib/acc/AccWinAvoid.lean — T46 shared library, P vs NP cell 5' (round 1306, unit route for W66, avoiding forcing).
  avoid_forced / w66_avoid: if every window of the placement contains, for every mod-2 combination c of the large
  gates, a position that c reads with even weight, then no window is parity-forced, so AccWinSplit.w66_split gives
  the unit bound m (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1) outright.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWinSplit
namespace LibAccWinAvoid
open LibMod (md)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccUnitMk (Inj)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Alt (xs)
open LibAccWinAlt (od)

theorem avoid_forced (S : Nat) (f : Nat → Bool) (h : ∃ p, p < S ∧ f p = false) : ¬ (∀ p, p < S → f p = true) := by
  intro hall
  obtain ⟨p, hp, hf⟩ := h
  rw [hall p hp] at hf; exact Bool.noConfusion hf

/-- **w66_avoid.** -/
theorem w66_avoid (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m)) (hn : ∀ i, pos i < n)
    (havoid : ∀ j C (c : Nat → Bool), j < m → C < 2 * L.length + 1 → ∃ p, p < S ∧
      xs (fun t => c t && od (wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p))))) L.length = false) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧ ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  cases LibAccWinSplit.w66_split n L G psi hc x hx D hfan S m pos hinj hn with
  | inl h => exact h
  | inr h =>
    obtain ⟨j, C, hj, hC, c, hf⟩ := h
    exact absurd hf (avoid_forced S _ (havoid j C c hj hC))

end LibAccWinAvoid

#print axioms LibAccWinAvoid.avoid_forced
#print axioms LibAccWinAvoid.w66_avoid
