/-
  lib/CompanionTr2.lean — T46 shared library, cycle 402 (first step of G73): trace of the square of the companion matrix.

  C = LibCompanion.comp c (m+1)  ((m+2)×(m+2), p(x) = x^{m+2} + Σ_{i≤m+1} c_i x^i):
    sq_diag_lo   i < m ⇒ (C²)_ii = 0
    sq_diag_m    (C²)_mm = −c_m
    sq_diag_top  (C²)_{m+1,m+1} = c_{m+1}² − c_m
    tr_sq        tr C² = c_{m+1}² − 2 c_m       (= p₂ = e₁² − 2e₂, Newton identity k = 2)
  ((C²)_ii = (C · column i)_i, column i is e_{i+1} (i ≤ m) or −c (CompanionCH.mul_e).)
  Lean 4 core only, no axioms.
-/
import lib.CircMul

namespace LibCompanionTr2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH

variable {R : Type} (K : CRing R) (c : Nat → R) (m : Nat)

theorem col_lo (i : Nat) (hi : i < m + 1) (l : Nat) : comp K c (m + 1) l i = ev K (i + 1) l := by
  show cond (Nat.beq i (m + 1)) (K.neg (c l)) (cond (Nat.beq l (i + 1)) K.one K.zero) = indK (toSemi K) (decide (l = i + 1))
  rw [LibDetAlt.beq_ne (Nat.ne_of_lt hi)]
  cases Nat.decEq l (i + 1) with
  | isTrue e => rw [e, LibMod.beq_self, decide_eq_true rfl]; rfl
  | isFalse e => rw [LibDetAlt.beq_ne e, decide_eq_false e]; rfl

theorem sq_lo (i : Nat) (hi : i < m + 1) :
    mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)) i i = comp K c (m + 1) i (i + 1) := by
  show mvec (toSemi K) (m + 2) (comp K c (m + 1)) (fun l => comp K c (m + 1) l i) i = _
  rw [LibCompanionCH2.mvec_congr K c (m + 1) _ _ (col_lo K c m i hi) i]
  exact mul_e K c (m + 1) (i + 1) (Nat.succ_lt_succ hi) i

theorem sq_diag_lo (i : Nat) (hi : i < m) :
    mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)) i i = K.zero := by
  rw [sq_lo K c m i (Nat.lt_trans hi (Nat.lt_succ_self m))]
  show cond (Nat.beq (i + 1) (m + 1)) (K.neg (c i)) (cond (Nat.beq i (i + 1 + 1)) K.one K.zero) = K.zero
  rw [LibDetAlt.beq_ne (fun e => by have e' := Nat.succ.inj e; subst e'; exact Nat.lt_irrefl _ hi),
    LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_succ_self (i + 1))))]
  rfl

theorem sq_diag_m : mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)) m m = K.neg (c m) := by
  rw [sq_lo K c m m (Nat.lt_succ_self m)]
  show cond (Nat.beq (m + 1) (m + 1)) (K.neg (c m)) _ = _
  rw [LibMod.beq_self]; rfl

theorem sq_diag_top :
    mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)) (m + 1) (m + 1)
      = K.add (K.mul (c (m + 1)) (c (m + 1))) (K.neg (c m)) := by
  show sum (toSemi K) (fun l => K.mul (comp K c (m + 1) (m + 1) l) (comp K c (m + 1) l (m + 1))) (rng (m + 1 + 1)) = _
  rw [LibDetRankOne.sum_snoc, LibDetRankOne.sum_snoc]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng m) (fun l hl => by
    have hl' := LibBinom.mem_rng hl
    show K.mul (cond (Nat.beq l (m + 1)) (K.neg (c (m + 1))) (cond (Nat.beq (m + 1) (l + 1)) K.one K.zero)) _ = K.zero
    rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_trans hl' (Nat.lt_succ_self m))),
      LibDetAlt.beq_ne (fun e => by have e' := Nat.succ.inj e; subst e'; exact Nat.lt_irrefl _ hl')]
    show K.mul K.zero _ = K.zero; lib_ring)]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
  show K.add (K.add K.zero
      (K.mul (cond (Nat.beq m (m + 1)) (K.neg (c (m + 1))) (cond (Nat.beq (m + 1) (m + 1)) K.one K.zero))
        (cond (Nat.beq (m + 1) (m + 1)) (K.neg (c m)) _)))
    (K.mul (cond (Nat.beq (m + 1) (m + 1)) (K.neg (c (m + 1))) _) (cond (Nat.beq (m + 1) (m + 1)) (K.neg (c (m + 1))) _)) = _
  rw [LibDetAlt.beq_ne (Nat.ne_of_lt (Nat.lt_succ_self m)), LibMod.beq_self]
  show K.add (K.add K.zero (K.mul K.one (K.neg (c m)))) (K.mul (K.neg (c (m + 1))) (K.neg (c (m + 1)))) = _
  lib_ring

/-- **tr C² = c_{m+1}² − 2c_m.** -/
theorem tr_sq : trace (toSemi K) (m + 2) (mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)))
    = K.add (K.mul (c (m + 1)) (c (m + 1))) (K.neg (K.add (c m) (c m))) := by
  show sum (toSemi K) (fun i => mmul (toSemi K) (m + 2) (comp K c (m + 1)) (comp K c (m + 1)) i i) (rng (m + 1 + 1)) = _
  rw [LibDetRankOne.sum_snoc, LibDetRankOne.sum_snoc, sq_diag_m, sq_diag_top]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) (rng m) (fun i hi => sq_diag_lo K c m i (LibBinom.mem_rng hi))]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng m) = K.zero from sum_zero (toSemi K) _]
  lib_ring

end LibCompanionTr2

#print axioms LibCompanionTr2.sq_diag_lo
#print axioms LibCompanionTr2.sq_diag_top
#print axioms LibCompanionTr2.tr_sq

#print axioms LibCompanionTr2.col_lo
#print axioms LibCompanionTr2.sq_lo
#print axioms LibCompanionTr2.sq_diag_m
