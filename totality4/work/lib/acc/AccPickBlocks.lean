/-
  lib/acc/AccPickBlocks.lean — T46 shared library, P vs NP cell 5' (round 1310, extracting disjoint small blocks).
  pick_blocks: Boolean vectors g p (p < S) of length K, a target tgt with some coordinate true, and an available set R.
  Repeatedly (fuel induction on the size of R): AccF2Alt.f2_alt on the vectors of R either gives a 0/1 combination
  inside R with XOR sums tgt -- cut to at most K elements by AccF2Shrink.extract and removed from R -- or a functional
  c with c.g p = 0 on all remaining p and c.tgt = 1, which stops. Output: a list of pairwise disjoint blocks inside R,
  each with at most K elements and XOR sums tgt, and a remainder R' forced by c, with |R| <= K * #blocks + |R'|.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Shrink
namespace LibAccPickBlocks
open LibAccCoverB (sumN)
open LibAccF2Alt (bx xs dot combo f2_alt xs_congr)
open LibAccF2Dep (sumN_congr)
open LibAccF2Shrink (cntX extract sumN_ge sumN_add)

/-- Each block is inside R, has at most K elements and XOR sums tgt; blocks are pairwise disjoint. -/
def Good (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) (R : Nat → Bool) : List (Nat → Bool) → Prop
  | [] => True
  | b :: bs => (∀ p, b p = true → R p = true) ∧ cntX b S ≤ K ∧ (∀ i, i < K → xs (fun p => b p && g p i) S = tgt i) ∧
      Good K S g tgt (fun p => R p && !b p) bs

theorem cnt_split (R b : Nat → Bool) (S : Nat) (hb : ∀ p, b p = true → R p = true) :
    cntX (fun p => R p && !b p) S + cntX b S = cntX R S := by
  unfold cntX
  rw [sumN_add]
  exact sumN_congr _ _ (fun p => by
    show cond (R p && !b p) 1 0 + cond (b p) 1 0 = cond (R p) 1 0
    cases e : b p
    · cases R p <;> rfl
    · rw [hb p e]; rfl) S

theorem zero_of_cnt (b : Nat → Bool) (S : Nat) (h : cntX b S = 0) : ∀ p, p < S → b p = false := fun p hp => by
  have := sumN_ge (fun p => cond (b p) 1 0) p S hp
  unfold cntX at h; rw [h] at this
  cases e : b p
  · rfl
  · rw [e] at this; exact absurd this (Nat.not_succ_le_zero 0)

/-- **pick_blocks.** -/
theorem pick_blocks (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) (i0 : Nat) (hi0 : i0 < K) (ht : tgt i0 = true) :
    ∀ F : Nat, ∀ R : Nat → Bool, cntX R S ≤ F →
    ∃ (bs : List (Nat → Bool)) (R' : Nat → Bool) (c : Nat → Bool),
      Good K S g tgt R bs ∧ (∀ p, R' p = true → R p = true) ∧ cntX R S ≤ K * bs.length + cntX R' S ∧
      (∀ p, p < S → R' p = true → dot c (g p) K = false) ∧ dot c tgt K = true
  | F, R, hF => by
    cases f2_alt K S (fun p i => R p && g p i) tgt with
    | inr h =>
      obtain ⟨c, hc1, hc2⟩ := h
      refine ⟨[], R, c, trivial, fun _ h => h, by show cntX R S ≤ K * 0 + cntX R S; rw [Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, fun p hp hR => ?_, hc2⟩
      have e := hc1 p hp
      unfold dot at e ⊢
      rw [xs_congr _ (fun i => c i && g p i) K (fun i _ => by show (c i && (R p && g p i)) = _; rw [hR]; rfl)] at e
      exact e
    | inl h =>
      obtain ⟨x, hx⟩ := h
      have hx' : ∀ i, i < K → xs (fun p => (x p && R p) && g p i) S = tgt i := fun i hi => by
        rw [← hx i hi]; unfold combo
        exact xs_congr _ _ S (fun p _ => LibAccF2Alt.and_assoc' _ _ _)
      obtain ⟨b, hbs, hbx, hbc⟩ := extract K S g tgt (cntX (fun p => x p && R p) S) (fun p => x p && R p) (Nat.le_refl _) hx'
      have hbR : ∀ p, b p = true → R p = true := fun p q => by
        have := hbs p q
        cases e : R p
        · rw [e] at this
          have hf : (x p && false) = false := by cases x p <;> rfl
          rw [hf] at this; exact Bool.noConfusion this
        · rfl
      have hpos : 1 ≤ cntX b S := by
        cases e : cntX b S
        · have z := zero_of_cnt b S e
          have := hbx i0 hi0
          rw [xs_congr _ (fun _ => false) S (fun p hp => by show (b p && g p i0) = false; rw [z p hp]; rfl),
            LibAccF2Alt.xs_ind.zero S, ht] at this
          exact Bool.noConfusion this
        · exact Nat.succ_le_succ (Nat.zero_le _)
      have hsp := cnt_split R b S hbR
      match F with
      | 0 =>
        exact absurd (Nat.le_trans (Nat.le_trans hpos (Nat.le_add_left _ _)) (Nat.le_trans (Nat.le_of_eq hsp) hF))
          (Nat.not_succ_le_zero 0)
      | F + 1 =>
        have hF' : cntX (fun p => R p && !b p) S ≤ F := by
          have : cntX (fun p => R p && !b p) S + 1 ≤ F + 1 :=
            Nat.le_trans (Nat.add_le_add_left hpos _) (Nat.le_trans (Nat.le_of_eq hsp) hF)
          exact Nat.le_of_succ_le_succ this
        obtain ⟨bs, R', c, hg, hsub, hcnt, hc1, hc2⟩ := pick_blocks K S g tgt i0 hi0 ht F _ hF'
        refine ⟨b :: bs, R', c, ⟨hbR, hbc, hbx, hg⟩, fun p q => ?_, ?_, hc1, hc2⟩
        · have := hsub p q
          cases e : R p
          · rw [e] at this; exact Bool.noConfusion this
          · rfl
        · rw [← hsp]
          show cntX (fun p => R p && !b p) S + cntX b S ≤ K * (bs.length + 1) + cntX R' S
          rw [Nat.mul_succ]
          have := Nat.add_le_add hcnt hbc
          exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))

end LibAccPickBlocks

#print axioms LibAccPickBlocks.cnt_split
#print axioms LibAccPickBlocks.zero_of_cnt
#print axioms LibAccPickBlocks.pick_blocks
