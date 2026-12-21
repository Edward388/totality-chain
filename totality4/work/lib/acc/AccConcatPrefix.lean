/-
  lib/acc/AccConcatPrefix.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the first M sets
  of the concatenated design (M ≤ p^kk). Any prefix of a design is a design with the same set size and common-position
  bound, so the output length can be chosen freely (for fixed ε: M ≈ 3q with q = p·2^(t+1), seed r = 2q). The scan
  over the 2^r seeds then decides gap unsatisfiability of tests on M bits once f is hard (scan_prefix).
    tkL, len_tkL, ntL_tkL       prefixes of the design list
    hit_prefix, scan_prefix     hitting set and scan for the prefix design
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScan

namespace LibAccConcatPrefix
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWGen LibAccNWPiece LibAccNWPolys LibAccNWDesSeed LibAccNWDesThm LibAccNWHitDes LibAccConcatPos LibAccConcatAgr
open LibAccConcatHit LibAccScan LibEulerCrit LibZp LibFFInst

def tkL : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | M + 1, S :: L => S :: tkL M L

theorem len_tkL : ∀ (M : Nat) (L : List (List Nat)), M ≤ L.length → (tkL M L).length = M
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | M + 1, _ :: L, h => congrArg (· + 1) (len_tkL M L (Nat.le_of_succ_le_succ h))

theorem ntL_tkL : ∀ (M : Nat) (L : List (List Nat)) (j : Nat), j < M → ntL (tkL M L) j = ntL L j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | M + 1, _ :: L, j + 1, h => ntL_tkL M L j (Nat.lt_of_succ_lt_succ h)

variable (m t kk M : Nat)

/-- **Hitting set from the first M sets of the concatenated design.** -/
theorem hit_prefix (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF)
    (hd : M * d < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * cntT (fun L => evA (asgB L) D) (cube M))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (2 ^ t * (k m + 1 + kk) - 1)) + 1 →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    ∃ s, s ∈ cube (2 * ((k m + 1) * 2 ^ (t + 1))) ∧ evA (asgB (nwD f (tkL M (desC m t kk)) s)) D = true := by
  have hlen : (tkL M (desC m t kk)).length = M := len_tkL M _ ((len_desC m t kk).symm ▸ hM)
  have hsj : ∀ j, j < M → Sj (tkL M (desC m t kk)) j = setC (k m) (t + 1) (pp (k m) kk j) := fun j hj =>
    (ntL_tkL M _ j hj).trans (sj_desC m t kk j (Nat.lt_of_lt_of_le hj hM))
  refine nw_hit_des f (tkL M (desC m t kk)) _ ((k m + 1) * 2 ^ (t + 1)) (2 ^ t * (k m + 1 + kk)) d D
    (fun j hj => ?_) (fun j i hji hi => ?_) (hlen.symm ▸ hd) (hlen.symm ▸ hH)
  · rw [hlen] at hj
    rw [hsj j hj]
    exact ⟨len_setC _ _ _, nd_setC _ _ _, lt_setC _ _ _⟩
  · rw [hlen] at hi
    rw [hsj i hi, hsj j (Nat.lt_trans hji hi)]
    have hi' := Nat.lt_of_lt_of_le hi hM
    have fi := pp_facts (k m) kk i hi'
    have fj := pp_facts (k m) kk j (Nat.lt_trans hji hi')
    exact concat_agr t m hp kk hT _ _ fi.1 fj.1 fi.2 fj.2 (pp_ne (k m) kk j i hji hi')

theorem len_nwD_prefix (hM : M ≤ (k m + 1) ^ kk) (f : List Bool → Bool) (s : List Bool) :
    (nwD f (tkL M (desC m t kk)) s).length = M :=
  (len_nwD f _ s).trans (len_tkL M _ ((len_desC m t kk).symm ▸ hM))

/-- **The scan over the prefix design decides the gap problem (unsat side and, for hard f, dense side).** -/
theorem scan_prefix (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (hM : M ≤ (k m + 1) ^ kk) (d : Nat)
    (f : List Bool → Bool) (D : AF) :
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      (∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (2 ^ t * (k m + 1 + kk) - 1)) + 1 →
        2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 *
            cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
          2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) :=
  ⟨fun h0 => scan_unsat _ D _ M (len_nwD_prefix m t kk M hM f) h0,
   fun hdense hd hH => scan_dense _ _ _ (hit_prefix m t kk M hp hT hM d f D (dense_gap _ _ d _ hdense hd) hH)⟩

end LibAccConcatPrefix

#print axioms LibAccConcatPrefix.len_tkL
#print axioms LibAccConcatPrefix.ntL_tkL
#print axioms LibAccConcatPrefix.hit_prefix
#print axioms LibAccConcatPrefix.len_nwD_prefix
#print axioms LibAccConcatPrefix.scan_prefix
