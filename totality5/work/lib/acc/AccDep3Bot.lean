import lib.acc.AccMidRed
/-
  lib/acc/AccDep3Bot.lean — T46 shared library, P vs NP cell 5' (round 391, wall W60/depth 3: bottom gates).
  After a block substitution bl (K blocks), a bottom MOD_6 gate hb (sum a_j x_j mod 6) is the explicit single-variable
  function cond (z k0) (hb (colsum k0 mod 6)) (hb 0) whenever every other block column sum vanishes mod 6 (bot_val).
  For a gate with at most one nonzero weight (at j0 = lnz) the block k0 = ktf bl j0 works (good_h0, via
  colsum_single); for a gate whose column sums all vanish any k0 works.
    colsum_single, kt_lt, good_h0, bot_val
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Bot
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum)
open LibAccHashSum (gsum_pt)
open LibAccBlockSub (sub colsum)
open LibAccMidRed (md_gsum_congr bottom_single)

/-- the only block a single-input gate can read. -/
def ktf (bl : Nat → Nat) (j0 : Nat) : Nat := cond (Nat.beq (bl j0) 0) 0 (Nat.pred (bl j0))

theorem colsum_single (a : Nat → Nat) (bl : Nat → Nat) (n k j0 : Nat) (hj0 : j0 < n)
    (hz : ∀ j, j < n → j ≠ j0 → md 6 (a j) = 0) :
    md 6 (colsum a bl n k) = md 6 (cond (Nat.beq (bl j0) (k + 1)) (a j0) 0) := by
  show md 6 (gsum (fun j => cond (Nat.beq (bl j) (k + 1)) (a j) 0) n) = _
  rw [md_gsum_congr 6 (by decide) _ (fun j => cond (Nat.beq j0 j) (cond (Nat.beq (bl j) (k + 1)) (a j) 0) 0) n
      (fun j hj => by
        match Nat.decEq j j0 with
        | isTrue e => rw [e, beq_self]; rfl
        | isFalse ne =>
          rw [beq_ne (fun e => ne e.symm)]
          show md 6 (cond (Nat.beq (bl j) (k + 1)) (a j) 0) = md 6 0
          cases Nat.beq (bl j) (k + 1)
          · rfl
          · exact hz j hj ne),
    gsum_pt (fun j => cond (Nat.beq (bl j) (k + 1)) (a j) 0) j0 n hj0]

theorem kt_lt (bl : Nat → Nat) (n K j0 : Nat) (hK : ∀ j, j < n → bl j ≤ K) (Kp : 0 < K) (hj0 : j0 < n) :
    ktf bl j0 < K := by
  show cond (Nat.beq (bl j0) 0) 0 (Nat.pred (bl j0)) < K
  have hb := hK j0 hj0
  cases e : bl j0 with
  | zero => exact Kp
  | succ b =>
    show cond (Nat.beq (b + 1) 0) 0 (Nat.pred (b + 1)) < K
    rw [e] at hb
    exact hb

/-- **A gate with one nonzero weight reads only block ktf.** -/
theorem good_h0 (a : Nat → Nat) (bl : Nat → Nat) (n K j0 : Nat) (hj0 : j0 < n)
    (hz : ∀ j, j < n → j ≠ j0 → md 6 (a j) = 0) :
    ∀ k, k < K → k ≠ ktf bl j0 → md 6 (colsum a bl n k) = 0 := by
  intro k _ hne
  rw [colsum_single a bl n k j0 hj0 hz]
  have hb : Nat.beq (bl j0) (k + 1) = false := by
    cases q : Nat.beq (bl j0) (k + 1)
    · rfl
    · have e : bl j0 = k + 1 := Nat.eq_of_beq_eq_true q
      apply absurd _ hne
      show k = cond (Nat.beq (bl j0) 0) 0 (Nat.pred (bl j0))
      rw [e]; rfl
  rw [hb]
  rfl

/-- **Bottom gate value after substitution.** -/
theorem bot_val (a : Nat → Nat) (hb : Nat → Nat) (bl : Nat → Nat) (n K k0 : Nat) (hK : ∀ j, j < n → bl j ≤ K)
    (hk0 : k0 < K) (h0 : ∀ k, k < K → k ≠ k0 → md 6 (colsum a bl n k) = 0) (z : Nat → Bool) :
    hb (md 6 (sw a (sub bl z) n)) = cond (z k0) (hb (md 6 (colsum a bl n k0))) (hb (md 6 0)) := by
  rw [bottom_single a bl n K k0 hK hk0 h0 z]
  cases z k0 <;> rfl

end LibAccDep3Bot

#print axioms LibAccDep3Bot.colsum_single
#print axioms LibAccDep3Bot.kt_lt
#print axioms LibAccDep3Bot.good_h0
#print axioms LibAccDep3Bot.bot_val
