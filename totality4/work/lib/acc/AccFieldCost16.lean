/-
  lib/acc/AccFieldCost16.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F16: the slot
  compilation compF of AccToLC in a charged model. compF visits every node of the formula once; at a node it appends
  the children's slots (at most (R + 1)·szA f of them, width_F), computes a depth (at most szA f steps) and, at a MOD
  gate, writes at most R pieces. Charging every node a fixed W (W = (R + 2)·szA f + R + 2 covers all three) and every
  list step W, the total charge cF W f satisfies
      cF W f + (W + 1) ≤ 2·(szA f + lvA f)·(W + 1)                                              (cF_le)
  so compiling the slots costs O((szA f + lvA f)·(R + 2)·szA f).
    cF, cL, cF_le, cL_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost15

namespace LibAccFieldCost16
open Found.Pnp815 LibAccCompose

mutual
/-- the charged compilation of a formula. -/
def cF (W : Nat) : AF → Nat
  | .var _ => 1
  | .neg f => cF W f + 1
  | .andG l => cL W l + W
  | .orG l => cL W l + W
  | .modG _ l => cL W l + W
/-- the charged compilation of a list. -/
def cL (W : Nat) : AFL → Nat
  | .nil => 0
  | .cons f l => cF W f + cL W l + W
end

mutual
theorem cF_le (W : Nat) : ∀ f : AF, cF W f + (W + 1) ≤ 2 * (szA f + lvA f) * (W + 1)
  | .var _ => by
    show 1 + (W + 1) ≤ 2 * (0 + 1) * (W + 1)
    have e : 2 * (0 + 1) * (W + 1) = 1 + (W + 1) + W := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | .neg f => by
    have ih := cF_le W f
    show cF W f + 1 + (W + 1) ≤ 2 * (szA f + 1 + lvA f) * (W + 1)
    have e : 2 * (szA f + 1 + lvA f) * (W + 1) = 2 * (szA f + lvA f) * (W + 1) + (W + 1) + (W + 1) := by
      generalize szA f = a; generalize lvA f = b; lib_nat
    rw [e]
    have e2 : cF W f + 1 + (W + 1) = (cF W f + (W + 1)) + 1 := by generalize cF W f = c; lib_nat
    rw [e2]
    refine Nat.le_trans (Nat.add_le_add_right ih 1) ?_
    have e3 : 2 * (szA f + lvA f) * (W + 1) + (W + 1) + (W + 1) = (2 * (szA f + lvA f) * (W + 1) + 1) + (W + (W + 1)) := by
      generalize 2 * (szA f + lvA f) * (W + 1) = a; lib_nat
    rw [e3]; exact Nat.le_add_right _ _
  | .andG l => by
    have ih := cL_le W l
    show cL W l + W + (W + 1) ≤ 2 * (szL l + 1 + lvL l) * (W + 1)
    have e : 2 * (szL l + 1 + lvL l) * (W + 1) = 2 * (szL l + lvL l) * (W + 1) + (W + (W + 1)) + 1 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]
    have e2 : cL W l + W + (W + 1) = cL W l + (W + (W + 1)) := Nat.add_assoc _ _ _
    rw [e2]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_add_right _ _)
  | .orG l => by
    have ih := cL_le W l
    show cL W l + W + (W + 1) ≤ 2 * (szL l + 1 + lvL l) * (W + 1)
    have e : 2 * (szL l + 1 + lvL l) * (W + 1) = 2 * (szL l + lvL l) * (W + 1) + (W + (W + 1)) + 1 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]
    have e2 : cL W l + W + (W + 1) = cL W l + (W + (W + 1)) := Nat.add_assoc _ _ _
    rw [e2]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_add_right _ _)
  | .modG _ l => by
    have ih := cL_le W l
    show cL W l + W + (W + 1) ≤ 2 * (szL l + 1 + lvL l) * (W + 1)
    have e : 2 * (szL l + 1 + lvL l) * (W + 1) = 2 * (szL l + lvL l) * (W + 1) + (W + (W + 1)) + 1 := by
      generalize szL l = a; generalize lvL l = b; lib_nat
    rw [e]
    have e2 : cL W l + W + (W + 1) = cL W l + (W + (W + 1)) := Nat.add_assoc _ _ _
    rw [e2]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (Nat.le_add_right _ _)
theorem cL_le (W : Nat) : ∀ l : AFL, cL W l ≤ 2 * (szL l + lvL l) * (W + 1)
  | .nil => Nat.zero_le _
  | .cons f l => by
    have h1 := cF_le W f
    have h2 := cL_le W l
    show cF W f + cL W l + W ≤ 2 * (szA f + szL l + (lvA f + lvL l)) * (W + 1)
    have e : 2 * (szA f + szL l + (lvA f + lvL l)) * (W + 1) =
        2 * (szA f + lvA f) * (W + 1) + 2 * (szL l + lvL l) * (W + 1) := by
      generalize szA f = a; generalize szL l = b; generalize lvA f = c; generalize lvL l = d; lib_nat
    rw [e]
    have e2 : cF W f + cL W l + W = (cF W f + W) + cL W l := by
      generalize cF W f = a; generalize cL W l = b; lib_nat
    rw [e2]
    exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ W) _) h1) h2
end

end LibAccFieldCost16

#print axioms LibAccFieldCost16.cF_le
#print axioms LibAccFieldCost16.cL_le
