/-
  lib/SbBridge.lean — T46 shared library, cycle 152: FTAChain.sb (truncated subtraction) = core subtraction — LibNatSub applied to the sb of the three trees.

    sb_eq_sub         FTAChain.sb m n = m − n
    sb_add_r          sb (a + b) b = a               (via LibNatSub.add_sub_r)
    sb_add_of_le      b ≤ a ⇒ sb a b + b = a
    sb_zero_of_le     a ≤ b ⇒ sb a b = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NatSub
import FTAChain

namespace LibSbBridge

theorem sb_eq_sub (m : Nat) : ∀ n, FTAChain.sb m n = m - n
  | 0 => rfl
  | n + 1 => by
    show FTAChain.pre (FTAChain.sb m n) = Nat.pred (m - n)
    rw [FTAChain.pre_eq, sb_eq_sub m n]

theorem sb_add_r (a b : Nat) : FTAChain.sb (a + b) b = a := by rw [sb_eq_sub]; exact LibNatSub.add_sub_r a b
theorem sb_add_of_le {a b : Nat} (h : b ≤ a) : FTAChain.sb a b + b = a := by rw [sb_eq_sub]; exact LibNatSub.sub_add h
theorem sb_zero_of_le {a b : Nat} (h : a ≤ b) : FTAChain.sb a b = 0 := by rw [sb_eq_sub]; exact LibNatSub.sub_eq_zero h

end LibSbBridge

#print axioms LibSbBridge.sb_eq_sub
#print axioms LibSbBridge.sb_add_of_le

#print axioms LibSbBridge.sb_add_r
#print axioms LibSbBridge.sb_zero_of_le
