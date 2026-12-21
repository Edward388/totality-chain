/-
  lib/Newton3.lean — T46 shared library, cycle 412 (G76c3): Newton identity k = 3 for the companion matrix.

  C = LibCompanion.comp c (m+2)  (n = m + 2 ≥ 2):
    tr_cube    tr C³ = −c_n³ + 3 c_n c_{n−1} − 3 c_{n−2}       (= p₃ = e₁³ − 3e₁e₂ + 3e₃)
  (Terms i ≤ m−1: the i-component of e_{i+3} is 0; i = m, m+1, m+2 give (C^s(−c))_i, s = 0, 1, 2 — CompanionCols.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionCols

namespace LibNewton3
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2 LibCompanionCols

variable {R : Type} (K : CRing R) (c : Nat → R) (m : Nat)

/-- **tr C³ = −c_n³ + 3c_nc_{n−1} − 3c_{n−2}** (n = m + 2). -/
theorem tr_cube :
    trace (toSemi K) (m + 3) (mpow (toSemi K) (m + 3) (comp K c (m + 2)) 3)
      = K.add (K.add (K.neg (K.mul (c (m + 2)) (K.mul (c (m + 2)) (c (m + 2)))))
          (K.mul (K.add (K.one) (K.add K.one K.one)) (K.mul (c (m + 2)) (c (m + 1)))))
          (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (c m))) := by
  rw [← LibPowTrace.ptr_trace K c (m + 2) 3]
  show sum (toSemi K) (fun i => itv K c (m + 2) (ev K i) 3 i) (rng (m + 2 + 1)) = _
  rw [LibDetRankOne.sum_snoc, LibDetRankOne.sum_snoc, LibDetRankOne.sum_snoc]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng m) (fun i hi => by
    have hi' := LibBinom.mem_rng hi
    rw [below K c (m + 2) i 3 (by
      show i + 3 ≤ m + 2
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_of_lt hi'))) i]
    show indK (toSemi K) (decide (i = i + 3)) = K.zero
    rw [decide_eq_false (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i + 1) 2)))]; rfl)]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
  rw [beyond K c (m + 2) m 3 0 (Nat.le_add_right m 2) (by lib_nat) m,
    beyond K c (m + 2) (m + 1) 3 1 (Nat.succ_le_succ (Nat.le_succ m)) (by lib_nat) (m + 1),
    beyond K c (m + 2) (m + 2) 3 2 (Nat.le_refl _) (by lib_nat) (m + 2)]
  have s1 : ∀ j, j < m + 2 → itv K c (m + 2) (negc K c) 1 (j + 1)
      = K.add (negc K c j) (K.mul (K.neg (c (j + 1))) (negc K c (m + 2))) :=
    fun j hj => cv_succ K c (m + 2) (negc K c) j hj
  have s2 : itv K c (m + 2) (negc K c) 2 (m + 2)
      = K.add (itv K c (m + 2) (negc K c) 1 (m + 1)) (K.mul (K.neg (c (m + 2))) (itv K c (m + 2) (negc K c) 1 (m + 2))) :=
    cv_succ K c (m + 2) (itv K c (m + 2) (negc K c) 1) (m + 1) (Nat.lt_succ_self _)
  rw [s2, s1 m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_succ _)), s1 (m + 1) (Nat.lt_succ_self _)]
  show K.add (K.add (K.add K.zero (K.neg (c m)))
      (K.add (K.neg (c m)) (K.mul (K.neg (c (m + 1))) (K.neg (c (m + 2))))))
      (K.add (K.add (K.neg (c m)) (K.mul (K.neg (c (m + 1))) (K.neg (c (m + 2)))))
        (K.mul (K.neg (c (m + 2))) (K.add (K.neg (c (m + 1))) (K.mul (K.neg (c (m + 2))) (K.neg (c (m + 2))))))) = _
  lib_ring

end LibNewton3

#print axioms LibNewton3.tr_cube
