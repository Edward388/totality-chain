/-
  lang/FlagPos — T49 (O3') (v3): **two different indices cannot both be flagged when exactly one factor is**.
  For a list of indices Fs and factors Y f (f ∈ Fs), with ExactOne.cnt counting the flagged factors:
    one_flag    f ∈ Fs, Y f flagged ⇒ 1 ≤ cnt (Fs.map Y)
    two_flag    f ≠ g in Fs, both flagged ⇒ 2 ≤ cnt (Fs.map Y)
    unflag      cnt (Fs.map Y) = 1, Y f flagged, g ≠ f in Fs ⇒ Y g not flagged
  Use: Y c = φ_z(σ_c α); α ∈ P_1 flags c = 1, so every other conjugate is a unit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ExactOne

namespace FlagPos

open FTAChain YMChain FiniteRecChain ExactOne

variable {R A : Type} (d : R → Bool) (Y : A → R)

theorem one_flag (f : A) (hf : d (Y f) = true) : ∀ Fs : List A, f ∈ Fs → 1 ≤ cnt d (Fs.map Y)
  | [], h => nomatch h
  | _ :: t, h => by
    cases h with
    | head =>
      show 1 ≤ (if d (Y f) = true then 1 else 0) + cnt d (t.map Y)
      rw [hf, ite_pos' _ _ rfl]
      exact Nat.le_add_right 1 _
    | tail _ h' => exact Nat.le_trans (one_flag f hf t h') (Nat.le_add_left _ _)

theorem two_flag (f g : A) (hfg : f ≠ g) (hf : d (Y f) = true) (hg : d (Y g) = true) :
    ∀ Fs : List A, f ∈ Fs → g ∈ Fs → 2 ≤ cnt d (Fs.map Y)
  | [], h, _ => nomatch h
  | _ :: t, hf', hg' => by
    cases hf' with
    | head =>
      cases hg' with
      | head => exact absurd rfl hfg
      | tail _ hgt =>
        show 2 ≤ (if d (Y f) = true then 1 else 0) + cnt d (t.map Y)
        rw [hf, ite_pos' _ _ rfl]
        exact Nat.add_le_add_left (one_flag d Y g hg t hgt) 1
    | tail _ hft =>
      cases hg' with
      | head =>
        show 2 ≤ (if d (Y g) = true then 1 else 0) + cnt d (t.map Y)
        rw [hg, ite_pos' _ _ rfl]
        exact Nat.add_le_add_left (one_flag d Y f hf t hft) 1
      | tail _ hgt => exact Nat.le_trans (two_flag f g hfg hf hg t hft hgt) (Nat.le_add_left _ _)

/-- **only one flagged index**: the others are unflagged. -/
theorem unflag (Fs : List A) (hc : cnt d (Fs.map Y) = 1) (f g : A) (hfm : f ∈ Fs) (hgm : g ∈ Fs) (hfg : f ≠ g)
    (hf : d (Y f) = true) : d (Y g) = false := by
  cases hgd : d (Y g) with
  | false => rfl
  | true =>
    have h2 := two_flag d Y f g hfg hf hgd Fs hfm hgm
    rw [hc] at h2
    exact absurd h2 (Nat.not_succ_le_self 1)

end FlagPos

#print axioms FlagPos.one_flag
#print axioms FlagPos.two_flag
#print axioms FlagPos.unflag
