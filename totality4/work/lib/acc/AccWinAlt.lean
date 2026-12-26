/-
  lib/acc/AccWinAlt.lean — T46 shared library, P vs NP cell 5' (round 1304, unit route for W66, one window).
  win_alt: for a window of S positions idx p and k large gates (weight lists nthW L t), either there is a 0/1 block
  of odd size whose weights sum to 0 mod 2 at every large gate (the block hypothesis of AccUnitBlk/AccUnitW66), or
  some mod-2 combination c of the large gates reads every window position with odd weight (window parity forcing).
  From AccF2Alt.f2_alt with the augmented vectors (weights mod 2, 1) and target (0, ..., 0, 1); md2_sum turns mod-2
  sums of 0/1 blocks into XOR sums. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Alt
import lib.acc.AccUnitBlk
namespace LibAccWinAlt
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccUnitBlk (nthW)
open LibAccF2Alt (bx xs combo dot f2_alt xs_congr beq_self)

/-- Odd as a Boolean. -/
def od (w : Nat) : Bool := Nat.beq (md 2 w) 1

theorem md2_val (w : Nat) : md 2 w = cond (od w) 1 0 := by
  unfold od
  have h := LibMod.md_lt (Nat.succ_pos 1) w
  generalize md 2 w = r at h
  match r, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, hr => exact absurd hr (Nat.not_lt_of_le (Nat.le_add_left 2 r))

theorem md2_add (a b : Bool) : md 2 (cond a 1 0 + cond b 1 0) = cond (bx a b) 1 0 := by
  cases a <;> cases b <;> rfl

theorem md2_sum (f : Nat → Bool) (w : Nat → Nat) : ∀ S : Nat,
    md 2 (sumN (fun p => cond (f p) 1 0 * w p) S) = cond (xs (fun p => f p && od (w p)) S) 1 0
  | 0 => rfl
  | S + 1 => by
    have two : 0 < 2 := Nat.succ_pos 1
    show md 2 (sumN (fun p => cond (f p) 1 0 * w p) S + cond (f S) 1 0 * w S) =
      cond (bx (xs (fun p => f p && od (w p)) S) (f S && od (w S))) 1 0
    rw [LibMod.md_add two, md2_sum f w S]
    have e : md 2 (cond (f S) 1 0 * w S) = cond (f S && od (w S)) 1 0 := by
      cases f S
      · show md 2 (0 * w S) = 0; rw [Nat.zero_mul]; rfl
      · show md 2 (1 * w S) = cond (od (w S)) 1 0; rw [Nat.one_mul]; exact md2_val (w S)
    rw [e, md2_add]

theorem cond_eq1 (b : Bool) (h : cond b 1 0 = 1) : b = true := by cases b; exact Nat.noConfusion h; rfl
theorem cond_eq0 (b : Bool) (h : cond b 1 0 = 0) : b = false := by cases b; rfl; exact Nat.noConfusion h

/-- **win_alt.** -/
theorem win_alt (L : List (List Nat × Nat)) (S : Nat) (idx : Nat → Nat) :
    (∃ bk : Nat → Nat, (∀ p, bk p ≤ 1) ∧
      (∀ t, t < L.length → md 2 (sumN (fun p => bk p * wAt (nthW L t) (idx p)) S) = 0) ∧ md 2 (sumN bk S) = 1) ∨
    (∃ c : Nat → Bool, ∀ p, p < S → xs (fun t => c t && od (wAt (nthW L t) (idx p))) L.length = true) := by
  let k := L.length
  let a : Nat → Nat → Bool := fun p i => cond (Nat.beq i k) true (od (wAt (nthW L i) (idx p)))
  let b : Nat → Bool := fun i => Nat.beq i k
  have lt_ne : ∀ i, i < k → Nat.beq i k = false := fun i hi => by
    cases e : Nat.beq i k
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl _)
  cases f2_alt (k + 1) S a b with
  | inl h =>
    obtain ⟨x, hx⟩ := h
    refine Or.inl ⟨fun p => cond (x p) 1 0, fun p => show cond (x p) 1 0 ≤ 1 by cases x p; exact Nat.zero_le 1; exact Nat.le_refl 1, fun t ht => ?_, ?_⟩
    · rw [md2_sum]
      have e := hx t (Nat.lt_succ_of_lt ht)
      have e2 : combo x a S t = xs (fun p => x p && od (wAt (nthW L t) (idx p))) S := by
        unfold combo
        exact xs_congr _ _ S (fun p _ => by show (x p && cond (Nat.beq t k) true _) = _; rw [lt_ne t ht]; rfl)
      rw [← e2, e]; show cond (Nat.beq t k) 1 0 = 0; rw [lt_ne t ht]; rfl
    · have e := hx k (Nat.lt_succ_self k)
      have e2 : combo x a S k = xs (fun p => x p && od 1) S := by
        unfold combo
        exact xs_congr _ _ S (fun p _ => by show (x p && cond (Nat.beq k k) true _) = _; rw [beq_self]; rfl)
      have : sumN (fun p => cond (x p) 1 0) S = sumN (fun p => cond (x p) 1 0 * 1) S :=
        sumN_mul1 (fun p => cond (x p) 1 0) S
      rw [this, md2_sum, ← e2, e]; show cond (Nat.beq k k) 1 0 = 1; rw [beq_self]; rfl
  | inr h =>
    obtain ⟨c, hc1, hc2⟩ := h
    have hdb : dot c b k = false := by
      unfold dot
      rw [xs_congr _ (fun _ => false) k (fun i hi => by show (c i && Nat.beq i k) = false; rw [lt_ne i hi]; cases c i <;> rfl)]
      exact LibAccF2Alt.xs_ind.zero k
    have hck : c k = true := by
      have e : bx (dot c b k) (c k && Nat.beq k k) = true := hc2
      rw [hdb, beq_self] at e; cases hh : c k
      · rw [hh] at e; exact e
      · rfl
    refine Or.inr ⟨c, fun p hp => ?_⟩
    have e : bx (dot c (a p) k) (c k && a p k) = false := hc1 p hp
    have e2 : dot c (a p) k = xs (fun t => c t && od (wAt (nthW L t) (idx p))) k := by
      unfold dot
      exact xs_congr _ _ k (fun i hi => by show (c i && cond (Nat.beq i k) true _) = _; rw [lt_ne i hi]; rfl)
    have e3 : a p k = true := by show cond (Nat.beq k k) true _ = true; rw [beq_self]; rfl
    rw [e2, hck, e3] at e
    generalize xs (fun t => c t && od (wAt (nthW L t) (idx p))) k = z at e
    cases z
    · exact Bool.noConfusion e
    · rfl
where
  sumN_mul1 (f : Nat → Nat) : ∀ S : Nat, sumN f S = sumN (fun p => f p * 1) S
    | 0 => rfl
    | S + 1 => by
      show sumN f S + f S = sumN (fun p => f p * 1) S + f S * 1
      rw [sumN_mul1 f S, Nat.mul_one]

end LibAccWinAlt

#print axioms LibAccWinAlt.md2_val
#print axioms LibAccWinAlt.md2_add
#print axioms LibAccWinAlt.md2_sum
#print axioms LibAccWinAlt.cond_eq1
#print axioms LibAccWinAlt.cond_eq0
#print axioms LibAccWinAlt.win_alt
