/-
  lib/acc/AccPreSize.lean — T46 shared library, P vs NP cell 5' (round 1058, depth-d reach sizes).
  Size bounds for the threshold construction of AccFailDT: a layer gate's reach is at most lo times its fan-in when
  every lower propagated reach is at most lo (pre_le, layer_reach: total layer reach <= lo · layer wires); a gate that
  is neither big nor band propagates reach at most lo (prop_small); (number of big gates)(hi + 1) <= total reach
  (big_few).
    pre_le, prop_small, big_few, layer_reach
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScaleDT
namespace LibAccPreSize
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX gsum_le gsum_mul)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Scale (cX_orR cX_cond cX_le)
open LibAccFailD (rnext)
open LibAccFailDT (bigT bandT)

/-- **Reach of a layer gate:** at most lo times its fan-in when every lower reach is at most lo. -/
theorem pre_le (n R lo : Nat) (w : Nat → Nat → Nat) (Q : Nat → Nat → Bool) (i : Nat)
    (hQ : ∀ t, t < R → cX (Q t) n ≤ lo) : cX (rnext R w Q i) n ≤ lo * cX (Ns w i) R := by
  refine Nat.le_trans (cX_orR (fun t j => Ns w i t && Q t j) n R) ?_
  rw [show cX (Ns w i) R = gsum (fun t => ind (Ns w i t)) R from rfl, ← gsum_mul]
  refine gsum_le _ _ R (fun t ht => ?_)
  show cX (fun j => Ns w i t && Q t j) n ≤ lo * ind (Ns w i t)
  rw [cX_cond]
  cases Ns w i t
  · exact Nat.zero_le _
  · show cX (Q t) n ≤ lo * 1; rw [Nat.mul_one]; exact hQ t ht

/-- **Propagated reach is small:** a gate below m that is neither big nor band has reach at most lo. -/
theorem prop_small (n m lo hi : Nat) (pre : Nat → Nat → Bool) (i : Nat) (hi' : i < m) :
    cX (fun j => !(bigT n hi pre i || bandT n m lo hi pre i) && pre i j) n ≤ lo := by
  rw [cX_cond]
  show cond (!(Nat.blt hi (cX (pre i) n) || (Nat.blt i m && !(Nat.blt hi (cX (pre i) n)) && Nat.blt lo (cX (pre i) n))))
    (cX (pre i) n) 0 ≤ lo
  rw [LibAccSignQ.blt_lt hi']
  cases e1 : Nat.blt hi (cX (pre i) n)
  · cases e2 : Nat.blt lo (cX (pre i) n)
    · show cX (pre i) n ≤ lo
      match Nat.lt_or_ge lo (cX (pre i) n) with
      | .inl l =>
        have q : Nat.blt lo (cX (pre i) n) = true := Nat.ble_eq_true_of_le l
        rw [q] at e2; exact absurd e2 (fun q => Bool.noConfusion q)
      | .inr g => exact g
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **Big gates are few:** (number of big gates below m) (hi + 1) <= total reach below m. -/
theorem big_few (n m hi : Nat) (pre : Nat → Nat → Bool) :
    cntS (bigT n hi pre) m * (hi + 1) ≤ gsum (fun i => cX (pre i) n) m := by
  rw [cntS_eq, Nat.mul_comm, ← gsum_mul]
  refine gsum_le _ _ m (fun i _ => ?_)
  cases e : bigT n hi pre i
  · exact Nat.zero_le _
  · show (hi + 1) * 1 ≤ cX (pre i) n
    rw [Nat.mul_one]
    exact Nat.le_of_ble_eq_true e

/-- **Layer reach:** the total reach of a layer of m gates over R small lower gates is at most lo times its wires. -/
theorem layer_reach (n R m lo : Nat) (w : Nat → Nat → Nat) (Q : Nat → Nat → Bool) (hQ : ∀ t, t < R → cX (Q t) n ≤ lo) :
    gsum (fun i => cX (rnext R w Q i) n) m ≤ lo * gsum (fun i => cX (Ns w i) R) m := by
  rw [← gsum_mul]
  exact gsum_le _ _ m (fun i _ => pre_le n R lo w Q i hQ)

end LibAccPreSize

#print axioms LibAccPreSize.pre_le
#print axioms LibAccPreSize.prop_small
#print axioms LibAccPreSize.big_few
#print axioms LibAccPreSize.layer_reach
