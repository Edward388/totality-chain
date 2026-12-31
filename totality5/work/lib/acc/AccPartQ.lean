/-
  lib/acc/AccPartQ.lean — T46 shared library, P vs NP cell 5' (round 861). **Pair assignment restricted to a set of
  pairs.** AccAssign.part for the pairs satisfying a predicate Qc (Qc x y implies x != y): if every such pair has an
  eligible gate, the number of such pairs equals the sum over gates of the Qc-pairs each gate wins (partQ), and the
  Qc-pairs a gate wins are at most all pairs it wins (aGQ_le, so AccGateWin.gate_win bounds them). Used for the AND of
  two half parities, whose pair coefficients are nonzero only on cross pairs. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQuadPartner
namespace LibAccPartQ
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashSum (gsum_swap)
open LibAccAssign (win sum_win sum_zero)
open LibAccAsgBound (aG)
open LibAccTopPartners (exB_of)

/-- Qc-pairs won by gate g. -/
def aGQ (n r : Nat) (Qc : Nat → Nat → Bool) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) : Nat :=
  gsum (fun x => gsum (fun y => ind (Qc x y && win (P x y) w r g)) n) n

/-- **Restricted pair assignment.** -/
theorem partQ (n r : Nat) (Qc : Nat → Nat → Bool) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat)
    (hcov : ∀ x y, x < n → y < n → Qc x y = true → ∃ g, g < r ∧ P x y g = true) :
    gsum (fun x => gsum (fun y => ind (Qc x y)) n) n = gsum (fun g => aGQ n r Qc P w g) r := by
  have inner : ∀ x y, x < n → y < n →
      gsum (fun g => ind (Qc x y && win (P x y) w r g)) r = ind (Qc x y) := by
    intro x y hx hy
    cases b : Qc x y
    · exact sum_zero _ r (fun _ _ => rfl)
    · obtain ⟨g, hg, pg⟩ := hcov x y hx hy b
      exact sum_win (P x y) w r (exB_of _ r g hg pg)
  have s1 : gsum (fun g => aGQ n r Qc P w g) r
      = gsum (fun x => gsum (fun g => gsum (fun y => ind (Qc x y && win (P x y) w r g)) n) r) n :=
    gsum_swap (fun g x => gsum (fun y => ind (Qc x y && win (P x y) w r g)) n) n r
  rw [s1]
  exact (gsum_congr _ _ n (fun x hx => Eq.trans
      (gsum_swap (fun g y => ind (Qc x y && win (P x y) w r g)) n r)
      (gsum_congr _ _ n (fun y hy => inner x y hx hy)))).symm

theorem ind_le (a b : Bool) (h : a = true → b = true) : ind a ≤ ind b := by
  cases a
  · cases b <;> decide
  · rw [h rfl]; exact Nat.le_refl _

theorem gsum_mono (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) : ∀ n, gsum f n ≤ gsum g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (gsum_mono f g h n) (h n)

/-- **Restricted wins are at most all wins.** -/
theorem aGQ_le (n r : Nat) (Qc : Nat → Nat → Bool) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat)
    (hQ : ∀ x y, Qc x y = true → x ≠ y) : aGQ n r Qc P w g ≤ aG n r P w g :=
  gsum_mono _ _ (fun x => gsum_mono _ _ (fun y => ind_le _ _ (fun h => by
    cases hq : Qc x y
    · rw [hq] at h; exact Bool.noConfusion h
    · rw [hq, Bool.true_and] at h
      have ne : Nat.beq x y = false := by
        cases e : Nat.beq x y
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e) (hQ x y hq)
      show (!Nat.beq x y && win (P x y) w r g) = true
      rw [ne, h]; rfl)) n) n

end LibAccPartQ

#print axioms LibAccPartQ.aGQ
#print axioms LibAccPartQ.partQ
#print axioms LibAccPartQ.ind_le
#print axioms LibAccPartQ.gsum_mono
#print axioms LibAccPartQ.aGQ_le
