/-
  ym/BridgeLogic — T45, cycle 3 (B): the bridge reduced to one hypothesis on the block map.

  The coupling after k block steps is measured in units of a decrement δ: a level lev k ∈ ℕ.
  Hypothesis (H_dec): every block step lowers the level by at least one until the level is at most
  the strong-coupling threshold t0 (for β < β0 = 1/1764, YMChain.gap_explicit).
    reach_threshold   (H_dec) ⇒ some n ≤ lev 0 + 1 has lev n ≤ t0
    bridge_decay      (H_dec) + strong-coupling decay at every scale whose level is ≤ t0
                      + exactness of blocking (a coarse correlation at distance s is the fine one at
                      distance 2^n s, YMChain.block_rp / block_decay) ⇒ there is n ≤ lev 0 + 1 with
                      Corr(2^n s) · 2^s ≤ 2 for every s, at the original spacing and for every L.
  At fixed β this is a mass ≥ ln 2 / 2^n uniform in L. NUMERIC_T45B.txt measures (H_dec) for the
  Migdal–Kadanoff map of SU(2): δ ≥ 0.025 over β ∈ [1/48, 32]. For the real block-spin map (H_dec) is
  the remaining lemma.

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace BridgeLogic

open YMChain

/-- (H_dec) for a sequence of levels. -/
def Hdec (lev : Nat → Nat) (t0 : Nat) : Prop := ∀ k, lev (k + 1) + 1 ≤ lev k ∨ lev k ≤ t0

theorem reach_aux (lev : Nat → Nat) (t0 : Nat) (h : Hdec lev t0) :
    ∀ m, (∃ n, n ≤ m ∧ lev n ≤ t0) ∨ lev m + m ≤ lev 0
  | 0 => Or.inr (Nat.le_refl _)
  | m + 1 => by
    cases reach_aux lev t0 h m with
    | inl hex =>
      obtain ⟨n, hn, hl⟩ := hex
      exact Or.inl ⟨n, Nat.le_succ_of_le hn, hl⟩
    | inr hm =>
      cases h m with
      | inl hd =>
        -- lev (m+1) + (m+1) = (lev (m+1) + 1) + m ≤ lev m + m ≤ lev 0
        refine Or.inr (Nat.le_trans ?_ hm)
        have e : lev (m + 1) + (m + 1) = lev (m + 1) + 1 + m := by
          rw [Nat.add_assoc, Nat.add_comm 1 m]
        rw [e]
        exact Nat.add_le_add_right hd m
      | inr ht => exact Or.inl ⟨m, Nat.le_succ m, ht⟩

theorem reach_threshold (lev : Nat → Nat) (t0 : Nat) (h : Hdec lev t0) :
    ∃ n, n ≤ lev 0 + 1 ∧ lev n ≤ t0 := by
  cases reach_aux lev t0 h (lev 0 + 1) with
  | inl hex => exact hex
  | inr hc =>
    -- lev (lev 0 + 1) + (lev 0 + 1) ≤ lev 0 is impossible
    exact absurd (Nat.le_trans (Nat.le_add_left (lev 0 + 1) _) hc) (Nat.not_succ_le_self (lev 0))

/-- **The bridge, given (H_dec).** `corr n s` is the connected correlation at block scale `n` and
    coarse distance `s`; `pow2 s` stands for 2^s in the ordered ring. -/
theorem bridge_decay {R : Type} (K : DetChain.CRing R) (O : ORing K)
    (lev : Nat → Nat) (t0 : Nat) (h : Hdec lev t0)
    (corr : Nat → Nat → R) (pow2 : Nat → R) (two : R)
    (hsc : ∀ n, lev n ≤ t0 → ∀ s, O.le (K.mul (corr n s) (pow2 s)) two)
    (hblock : ∀ n s, corr n s = corr 0 (2 ^ n * s)) :
    ∃ n, n ≤ lev 0 + 1 ∧ ∀ s, O.le (K.mul (corr 0 (2 ^ n * s)) (pow2 s)) two := by
  obtain ⟨n, hn, hl⟩ := reach_threshold lev t0 h
  exact ⟨n, hn, fun s => by rw [← hblock n s]; exact hsc n hl s⟩

end BridgeLogic

#print axioms BridgeLogic.reach_aux
#print axioms BridgeLogic.reach_threshold
#print axioms BridgeLogic.bridge_decay
