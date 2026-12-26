import lib.acc.AccDep2ModQ
import lib.acc.AccDep2Gen
/-
  lib/acc/AccHardRestrict.lean — T46 shared library, P vs NP cell 5' (round 380, wall W60: Hard6 under restrictions).
  Hard6 passes up from restrictions: if g with some coordinates fixed to a base point (free set P) is Hard6 on the
  |P|-cube, then g is Hard6 on the whole cube (hard_restrict) — forms split into a constant plus a form of the free
  part (AccDep2Gen.sw_mix). Instance: MOD_q with any offset c, beq ((c + |y|) mod q) 0, is Hard6 once e ≤ Q of the
  coordinates fixed to 1 make c + e ≡ 0 (hard_offset).
    hard_restrict, cnt_tail, sw_head, hard_offset
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccHardRestrict
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (cntS selF)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen (mixF sw_mix)

/-- **Hard6 passes up from a restriction.** -/
theorem hard_restrict (g : (Nat → Bool) → Bool) (k s : Nat) (P base : Nat → Bool)
    (h : Hard6 (fun y => g (mixF P base y)) (cntS P k) s) : Hard6 g k s := by
  intro A Out hinv hc
  apply h (fun i t => A i (selF P k t)) (fun y => Out (mixF P base y))
  · intro y1 y2 hf
    apply hinv
    intro i hi
    rw [sw_mix P base y1 (A i) k, sw_mix P base y2 (A i) k,
      ← LibMod.md_add_r (by decide : 0 < 6) _ (sw (fun t => A i (selF P k t)) y1 (cntS P k)),
      ← LibMod.md_add_r (by decide : 0 < 6) _ (sw (fun t => A i (selF P k t)) y2 (cntS P k)), hf i hi]
  · intro y
    exact hc (mixF P base y)

theorem cnt_tail (e : Nat) : ∀ k', cntS (fun j => Nat.ble e j) (e + k') = k' := by
  have pre : ∀ m, m ≤ e → cntS (fun j => Nat.ble e j) m = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show cntS (fun j => Nat.ble e j) m + cond (Nat.ble e m) 1 0 = 0
      rw [ih (Nat.le_of_succ_le hm)]
      cases q : Nat.ble e m
      · rfl
      · exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true q) (Nat.le_refl m)) (Nat.not_le_of_gt hm)
  intro k'
  induction k' with
  | zero => exact pre e (Nat.le_refl e)
  | succ k' ih =>
    show cntS (fun j => Nat.ble e j) (e + k') + cond (Nat.ble e (e + k')) 1 0 = k' + 1
    rw [ih, Nat.ble_eq_true_of_le (Nat.le_add_right e k')]
    rfl

theorem sw_head (e : Nat) : ∀ k', sw (fun j => cond (Nat.ble e j) 0 1) (fun _ => true) (e + k') = e := by
  have pre : ∀ m, m ≤ e → sw (fun j => cond (Nat.ble e j) 0 1) (fun _ => true) m = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      show sw (fun j => cond (Nat.ble e j) 0 1) (fun _ => true) m + cond (Nat.ble e m) 0 1 = m + 1
      rw [ih (Nat.le_of_succ_le hm)]
      cases q : Nat.ble e m
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true q) (Nat.not_le_of_gt hm)
  intro k'
  induction k' with
  | zero => exact pre e (Nat.le_refl e)
  | succ k' ih =>
    show sw (fun j => cond (Nat.ble e j) 0 1) (fun _ => true) (e + k') + cond (Nat.ble e (e + k')) 0 1 = e
    rw [ih, Nat.ble_eq_true_of_le (Nat.le_add_right e k')]
    rfl

/-- **MOD_q with an offset.** If c + e ≡ 0 mod q and k = e + k' with k' ≥ L + Q, then beq ((c + |y|) mod q) 0 is
  Hard6 on the k-cube for s forms. -/
theorem hard_offset (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (c e k' s L : Nat) (hce : md (Q + 1) (c + e) = 0)
    (hL : 6 ^ L * 6 ^ s < 7 ^ L) (hn : L + Q ≤ k') :
    Hard6 (fun y => Nat.beq (md (Q + 1) (c + sw (fun _ => 1) y (e + k'))) 0) (e + k') s := by
  apply hard_restrict _ (e + k') s (fun j => Nat.ble e j) (fun _ => true)
  rw [cnt_tail e k']
  refine LibAccDep2Gen2.hard_congr _ (fun y => Nat.beq (md (Q + 1) (sw (fun _ => 1) y k')) 0) _ _ ?_ ?_
  · intro y
    show Nat.beq (md (Q + 1) (c + sw (fun _ => 1) (mixF (fun j => Nat.ble e j) (fun _ => true) y) (e + k'))) 0
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) y k')) 0
    rw [sw_mix, sw_head e k', cnt_tail e k', ← Nat.add_assoc, LibMod.md_add (Nat.succ_pos Q), hce, Nat.zero_add,
      LibMod.md_md (Nat.succ_pos Q)]
  · exact LibAccDep2ModQ.hard_modq Q h6 k' s L hL hn

end LibAccHardRestrict

#print axioms LibAccHardRestrict.hard_restrict
#print axioms LibAccHardRestrict.cnt_tail
#print axioms LibAccHardRestrict.sw_head
#print axioms LibAccHardRestrict.hard_offset
