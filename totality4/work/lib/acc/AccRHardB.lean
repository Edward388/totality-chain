import lib.acc.AccHardRestrict
import lib.acc.AccDep2Gen2
/-
  lib/acc/AccRHardB.lean — T46 shared library, P vs NP cell 5' (round 384, wall W60: restriction hardness, any base).
  RHardB f n C: for every free set P, every base point (values outside P) and s, C (s + 2) ≤ |P| gives Hard6 of the
  restricted function on the |P|-cube with s + 1 forms. MOD_q (q = Q + 1, 6 ≢ 0 mod q) is RHardB with C = 12 + 2Q
  (rhardB_modq): the base contributes an offset c, and e = (Q c mod q) ≤ Q more fixed coordinates cancel it
  (off_hard, via AccHardRestrict.hard_offset). RHardB implies RHard (rhardB_rhard).
    off_hard, rhardB_modq, emb_mix, rhardB_rhard
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccRHardB
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (cntS selF)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen (mixF sw_mix)
open LibAccDep2Gen2 (RHard hard_congr)
open LibAccSignLinN (key12)

def RHardB (f : (Nat → Bool) → Bool) (n C : Nat) : Prop :=
  ∀ (P base : Nat → Bool) (s : Nat), C * (s + 2) ≤ cntS P n → Hard6 (fun y => f (mixF P base y)) (cntS P n) (s + 1)

/-- MOD_q with offset c on a k-cube is Hard6 for s + 1 forms once (12 + 2Q)(s + 2) ≤ k. -/
theorem off_hard (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (c k s : Nat) (hk : (12 + 2 * Q) * (s + 2) ≤ k) :
    Hard6 (fun y => Nat.beq (md (Q + 1) (c + sw (fun _ => 1) y k)) 0) k (s + 1) := by
  have qp : 0 < Q + 1 := Nat.succ_pos Q
  have he : md (Q + 1) (Q * c) ≤ Q := Nat.le_of_lt_succ (md_lt qp (Q * c))
  have hce : md (Q + 1) (c + md (Q + 1) (Q * c)) = 0 := by
    rw [md_add_r qp]
    exact md_zero_of_dvd qp ⟨c, by lib_nat⟩
  have big : Q + (12 * (s + 1 + 1) + Q) ≤ k := by
    have e : (12 + 2 * Q) * (s + 2) = Q + (12 * (s + 1 + 1) + Q) + 2 * Q * (s + 1) := by lib_nat
    rw [e] at hk
    exact Nat.le_trans (Nat.le_add_right _ _) hk
  have ek : md (Q + 1) (Q * c) ≤ k := Nat.le_trans he (Nat.le_trans (Nat.le_add_right Q _) big)
  match Nat.le.dest ek with
  | ⟨k', hk'⟩ =>
    subst hk'
    have hn : 12 * (s + 1 + 1) + Q ≤ k' := by
      match Nat.lt_or_ge k' (12 * (s + 1 + 1) + Q) with
      | .inl l => exact absurd big (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add_right he k') (Nat.add_lt_add_left l Q)))
      | .inr g => exact g
    exact LibAccHardRestrict.hard_offset Q h6 c _ k' (s + 1) (12 * (s + 1 + 1)) hce (key12 (s + 1)) hn

/-- **MOD_q is restriction-hard at every base point with C = 12 + 2Q.** -/
theorem rhardB_modq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n : Nat) :
    RHardB (fun x => Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) n (12 + 2 * Q) := by
  intro P base s hs
  apply hard_congr _ (fun y => Nat.beq (md (Q + 1) (sw (fun j => cond (P j) 0 1) base n + sw (fun _ => 1) y (cntS P n))) 0) _ _
    (fun y => by show Nat.beq (md (Q + 1) (sw (fun _ => 1) (mixF P base y) n)) 0 = _; rw [sw_mix])
  exact off_hard Q h6 _ (cntS P n) s hs

theorem emb_mix (P : Nat → Bool) (y : Nat → Bool) (j : Nat) : LibAccDep2Sub.emb P y j = mixF P (fun _ => false) y j := by
  show (P j && y (cntS P j)) = cond (P j) (y (cntS P j)) false
  cases P j <;> rfl

/-- **RHardB implies RHard** (base point 0). -/
theorem rhardB_rhard (f : (Nat → Bool) → Bool) (n C : Nat) (hf : ∀ x x', (∀ j, x j = x' j) → f x = f x')
    (h : RHardB f n C) : RHard f n C := by
  intro P s hs
  exact hard_congr _ _ _ _ (fun y => hf _ _ (emb_mix P y)) (h P (fun _ => false) s hs)

end LibAccRHardB

#print axioms LibAccRHardB.off_hard
#print axioms LibAccRHardB.rhardB_modq
#print axioms LibAccRHardB.emb_mix
#print axioms LibAccRHardB.rhardB_rhard
