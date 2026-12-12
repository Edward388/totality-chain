/-
  lib/CompanionTr.lean — T46 shared library, cycle 386 (G62): trace of the companion matrix.

    tr_comp    tr C = −c_n      (C = LibCompanion.comp c n, (n+1)×(n+1))
  (Together with Companion.det_comp: det C = (−1)^{n+1} c₀, the matrix version of sum and product of roots.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionCH2

namespace LibCompanionTr
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion

variable {R : Type} (K : CRing R)

/-- **tr C = −c_n.** -/
theorem tr_comp (c : Nat → R) (n : Nat) : trace (toSemi K) (n + 1) (comp K c n) = K.neg (c n) := by
  show sum (toSemi K) (fun i => comp K c n i i) (rng (n + 1)) = _
  rw [LibDetRankOne.sum_snoc]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng n) (fun i hi => by
    show cond (Nat.beq i n) (K.neg (c i)) (cond (Nat.beq i (i + 1)) K.one K.zero) = K.zero
    rw [LibDetAlt.beq_ne (Nat.ne_of_lt (LibBinom.mem_rng hi)), LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]
    rfl)]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _]
  show K.add K.zero (cond (Nat.beq n n) (K.neg (c n)) _) = _
  rw [LibMod.beq_self]; show K.add K.zero (K.neg (c n)) = _; lib_ring

end LibCompanionTr

#print axioms LibCompanionTr.tr_comp
