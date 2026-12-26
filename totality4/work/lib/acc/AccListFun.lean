/-
  lib/acc/AccListFun.lean — T46 shared library, P vs NP cell 5' (round 1268, ladder J6 preparation).
  A relation list with distinct indices below M is read as a coefficient function cfL: its weighted sums equal
  the sums over C < M of cfL L C * v C t (sumL_eq), and the number of nonzero coefficients is its length (len_eq).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJzsBlk
namespace LibAccListFun
open LibMod (md)
open LibAccCoverB (sumN sum_add)
open LibAccOddDep (sumL AllL DistL allL_mono)

/-- Coefficient of index C in a relation list (0 when absent). -/
def cfL : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | x :: L, C => cond (Nat.beq C x.1) x.2 (cfL L C)

theorem cf_absent (C : Nat) : ∀ L : List (Nat × Nat), AllL (fun y => y.1 ≠ C) L → cfL L C = 0
  | [], _ => rfl
  | x :: L, h => by
    show cond (Nat.beq C x.1) x.2 (cfL L C) = 0
    rw [LibAccTypeWiresN.beq_ne (fun e => h.1 e.symm)]
    exact cf_absent C L h.2

theorem split_pt (g w : Nat → Nat) (a c C : Nat) :
    cond (Nat.beq C a) c (g C) * w C + 0 * 0 = (cond (Nat.beq C a) 0 (g C)) * w C + (c * w C) * cond (true && Nat.beq C a) 1 0 := by
  cases h : Nat.beq C a
  · show g C * w C + 0 * 0 = g C * w C + c * w C * 0
    rw [Nat.mul_zero, Nat.mul_zero]
  · show c * w C + 0 * 0 = 0 * w C + c * w C * 1
    lib_nat

theorem cond_g (g : Nat → Nat) (a : Nat) (ha : g a = 0) (C : Nat) : cond (Nat.beq C a) 0 (g C) = g C := by
  cases h : Nat.beq C a
  · rfl
  · rw [LibMod.beq_true h, ha]; rfl

theorem sum_single (g w : Nat → Nat) (a c M : Nat) (ha : g a = 0) (hM : a < M) :
    sumN (fun C => cond (Nat.beq C a) c (g C) * w C) M = c * w a + sumN (fun C => g C * w C) M := by
  have e1 : sumN (fun C => cond (Nat.beq C a) c (g C) * w C) M =
      sumN (fun C => g C * w C + (c * w C) * cond (true && Nat.beq C a) 1 0) M :=
    LibAccTernPar.sum_congr _ _ M (fun C _ => by
      have := split_pt g w a c C
      rw [cond_g g a ha C, Nat.mul_zero, Nat.add_zero] at this
      exact this)
  rw [e1, sum_add, LibAccJzsBlk.sum_cond1 (fun C => c * w C) a true M hM]
  exact Nat.add_comm _ _

/-- **sumL_eq.** A relation list with distinct indices below M sums like its coefficient function. -/
theorem sumL_eq (v : Nat → Nat → Nat) (t M : Nat) : ∀ L : List (Nat × Nat), DistL L → AllL (fun x => x.1 < M) L →
    sumL v t L = sumN (fun C => cfL L C * v C t) M
  | [], _, _ => by
    show 0 = sumN (fun C => 0 * v C t) M
    exact (zero_sum M).symm
  | x :: L, hd, ha => by
    show x.2 * v x.1 t + sumL v t L = sumN (fun C => cond (Nat.beq C x.1) x.2 (cfL L C) * v C t) M
    rw [sum_single (cfL L) (fun C => v C t) x.1 x.2 M (cf_absent x.1 L hd.1) ha.1, sumL_eq v t M L hd.2 ha.2]
where
  zero_sum : ∀ n : Nat, sumN (fun C => 0 * v C t) n = 0
    | 0 => rfl
    | n + 1 => by
      show sumN (fun C => 0 * v C t) n + 0 * v n t = 0
      rw [zero_sum n, Nat.zero_mul]

theorem cf_le (P : Nat → Prop) (C : Nat) (hP : P 0) : ∀ L : List (Nat × Nat), AllL (fun x => P x.2) L → P (cfL L C)
  | [], _ => hP
  | x :: L, h => by
    show P (cond (Nat.beq C x.1) x.2 (cfL L C))
    cases Nat.beq C x.1
    · exact cf_le P C hP L h.2
    · exact h.1

theorem nz_cond (a c : Nat) (hc : c ≠ 0) (g : Nat → Nat) (C : Nat) :
    LibAccTernPar.nz (cond (Nat.beq C a) c (g C)) * 1 = cond (Nat.beq C a) 1 (LibAccTernPar.nz (g C)) * 1 := by
  cases Nat.beq C a
  · rfl
  · show cond (Nat.beq c 0) 0 1 * 1 = 1 * 1
    rw [LibAccTypeWiresN.beq_ne hc]; rfl

/-- **len_eq.** The number of indices with nonzero coefficient equals the length of the list. -/
theorem len_eq (M : Nat) : ∀ L : List (Nat × Nat), DistL L → AllL (fun x => x.1 < M ∧ x.2 ≠ 0) L →
    sumN (fun C => LibAccTernPar.nz (cfL L C) * 1) M = L.length
  | [], _, _ => zero_nz M
  | x :: L, hd, ha => by
    show sumN (fun C => LibAccTernPar.nz (cond (Nat.beq C x.1) x.2 (cfL L C)) * 1) M = L.length + 1
    rw [LibAccTernPar.sum_congr _ _ M (fun C _ => nz_cond x.1 x.2 ha.1.2 (cfL L) C),
      sum_single (fun C => LibAccTernPar.nz (cfL L C)) (fun _ => 1) x.1 1 M
        (by show cond (Nat.beq (cfL L x.1) 0) 0 1 = 0; rw [cf_absent x.1 L hd.1]; rfl) ha.1.1,
      len_eq M L hd.2 (allL_mono (fun _ h => h) L ha.2)]
    exact Nat.add_comm _ _
where
  zero_nz : ∀ n : Nat, sumN (fun C => LibAccTernPar.nz (cfL [] C) * 1) n = 0
    | 0 => rfl
    | n + 1 => by
      show sumN (fun C => LibAccTernPar.nz (cfL [] C) * 1) n + 0 * 1 = 0
      rw [zero_nz n]

end LibAccListFun

#print axioms LibAccListFun.cf_absent
#print axioms LibAccListFun.split_pt
#print axioms LibAccListFun.cond_g
#print axioms LibAccListFun.sum_single
#print axioms LibAccListFun.sumL_eq
#print axioms LibAccListFun.cf_le
#print axioms LibAccListFun.nz_cond
#print axioms LibAccListFun.len_eq
