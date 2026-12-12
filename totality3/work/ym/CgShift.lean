/-
  ym/CgShift — T45, G45a1: the Clebsch–Gordan count is invariant under raising the second spin and the
  total spin together, cg(j, k+1, m+1) = cg(j, k, m) whenever j ≤ k+1. Lean 4 core only, no axioms.
-/
import ym.CgSplit

namespace CgShift

open SU2Haar Fusion CgSplit

theorem dist_succ : ∀ j k, j ≤ k → dist j (k + 1) = dist j k + 1
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, k + 1, h => dist_succ j k (Nat.le_of_succ_le_succ h)

theorem dist_self_succ : ∀ k, dist (k + 1) k = 1
  | 0 => rfl
  | k + 1 => dist_self_succ k

theorem dist_self : ∀ k, dist k k = 0
  | 0 => rfl
  | k + 1 => dist_self k

theorem add_rc (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_rc a b c (Nat.succ.inj h)

theorem lp_tail (m j k : Nat) (h : j ≤ k + 1) : lp (m + 3) (dist j (k + 1)) = lp (m + 2) (dist j k) := by
  cases Nat.lt_or_ge j (k + 1) with
  | inl hl => rw [dist_succ j k (Nat.le_of_lt_succ hl)]; rfl
  | inr hg =>
    have e : j = k + 1 := Nat.le_antisymm h hg
    subst e
    rw [dist_self_succ k]
    rw [dist_self (k + 1)]; rfl

theorem cg_shift (j k m : Nat) (h : j ≤ k + 1) : cg j (k + 1) (m + 1) = cg j k m := by
  have a := cg_split j (k + 1) (m + 1)
  have b := cg_split j k m
  rw [lp_tail m j k h] at a
  have e : lp (m + 1) (j + (k + 1)) = lp m (j + k) := rfl
  rw [e, ← b] at a
  exact add_rc _ _ _ a

end CgShift

#print axioms CgShift.dist_succ
#print axioms CgShift.dist_self_succ
#print axioms CgShift.dist_self
#print axioms CgShift.add_rc
#print axioms CgShift.lp_tail
#print axioms CgShift.cg_shift
