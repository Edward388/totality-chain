/-
  lib/acc/AccNegGap.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: negation turns the PCP gap
  (all random strings accept / at most half accept) into the gap of the UNSAT test (no satisfying input / at least
  half satisfying). The counts of D and of its negation add up to 2^M (cnt_neg_cube); so a test formula accepted
  on every input has an unsatisfiable negation (neg_all), and one accepted on at most half of the inputs has a
  negation satisfied on at least half (neg_half). ModLe is kept by negation (modLe_neg).
    cnt_neg, cnt_neg_cube, add_self_zero, le_cancel_r, neg_all, neg_half, modLe_neg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccV2Core

namespace LibAccNegGap
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable
open LibKumTower LibAccAmpWitK LibAccEncLenA LibAccLEncT LibAccEasyL LibAccNoEasy LibAccEasyDec LibAccEncGBit
open LibAccClampV LibAccCell4Split LibAccGapScan

theorem cnt_neg (g : List Bool → Bool) : ∀ ws : List (List Bool),
    cntT (fun v => !g v) ws + cntT g ws = ws.length
  | [] => rfl
  | w :: ws => by
    show cntT (fun v => !g v) ws + (match !g w with | true => 1 | false => 0) +
      (cntT g ws + (match g w with | true => 1 | false => 0)) = ws.length + 1
    have ih := cnt_neg g ws
    cases g w with
    | true =>
      show cntT (fun v => !g v) ws + 0 + (cntT g ws + 1) = ws.length + 1
      rw [← ih]; lib_nat
    | false =>
      show cntT (fun v => !g v) ws + 1 + (cntT g ws + 0) = ws.length + 1
      rw [← ih]; lib_nat

theorem cnt_neg_cube (D : AF) (M : Nat) :
    cntT (fun L => evA (asgB L) (.neg D)) (cube M) + cntT (fun L => evA (asgB L) D) (cube M) = 2 ^ M := by
  rw [← LibAccEwAvg.len_cube M]
  exact cnt_neg (fun L => evA (asgB L) D) (cube M)

theorem add_self_zero (a : Nat) : ∀ P : Nat, a + P = P → a = 0
  | 0, h => h
  | P + 1, h => add_self_zero a P (Nat.succ.inj h)

theorem le_cancel_r (a b : Nat) : ∀ P : Nat, a + P ≤ b + P → a ≤ b
  | 0, h => h
  | P + 1, h => le_cancel_r a b P (Nat.le_of_succ_le_succ h)

/-- **Accepted everywhere: the negation is unsatisfiable.** -/
theorem neg_all (D : AF) (M : Nat) (h : cntT (fun L => evA (asgB L) D) (cube M) = 2 ^ M) :
    cntT (fun L => evA (asgB L) (.neg D)) (cube M) = 0 := by
  have e := cnt_neg_cube D M
  rw [h] at e
  exact add_self_zero _ _ e

/-- **Accepted on at most half: the negation is satisfied on at least half.** -/
theorem neg_half (D : AF) (M : Nat) (h : 2 * cntT (fun L => evA (asgB L) D) (cube M) ≤ 2 ^ M) :
    2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) (.neg D)) (cube M) := by
  have e := cnt_neg_cube D M
  generalize cntT (fun L => evA (asgB L) (.neg D)) (cube M) = a at e ⊢
  generalize cntT (fun L => evA (asgB L) D) (cube M) = b at e h
  generalize 2 ^ M = P at e h ⊢
  subst e
  have h2 : b + b ≤ a + b := by
    have : 2 * b = b + b := by lib_nat
    rw [← this]; exact h
  have h3 : b ≤ a := le_cancel_r b a b h2
  have : 2 * a = a + a := by lib_nat
  rw [this]
  exact Nat.add_le_add_left h3 a

theorem modLe_neg (Mm : Nat) (D : AF) (h : ModLe Mm D) : ModLe Mm (.neg D) := h

end LibAccNegGap

#print axioms LibAccNegGap.cnt_neg
#print axioms LibAccNegGap.cnt_neg_cube
#print axioms LibAccNegGap.add_self_zero
#print axioms LibAccNegGap.le_cancel_r
#print axioms LibAccNegGap.neg_all
#print axioms LibAccNegGap.neg_half
#print axioms LibAccNegGap.modLe_neg
