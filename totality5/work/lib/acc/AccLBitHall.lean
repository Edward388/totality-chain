/-
  lib/acc/AccLBitHall.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: interface for the hall step.
  genO_congr_lt: functions equal on s, …, s+n−1 give equal tables. tab_of_agree: under EasyAdvK's data (agreement and
  the advice condition), any g : Nat → Bool equal to the advice-bit language on every i < n (for instance a formula
  given by the hall hypothesis, with (G, K, A, advB A y0) fixed and only i free) has table y0 over i < n.
    genO_congr_lt, tab_of_agree
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAmpWitK

namespace LibAccLBitHall
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLBitAdv LibAccLBitTab LibAccFieldTable LibKumTower

theorem genO_congr_lt (h h' : Nat → Bool) : ∀ (n s : Nat), (∀ i, s ≤ i → i < s + n → h i = h' i) →
    genO h s n = genO h' s n
  | 0, _, _ => rfl
  | n + 1, s, hh => by
    have e : s + 1 + n = s + (n + 1) := by lib_nat
    show h s :: genO h (s + 1) n = h' s :: genO h' (s + 1) n
    rw [hh s (Nat.le_refl s) (Nat.lt_add_of_pos_right (Nat.succ_pos n)),
      genO_congr_lt h h' n (s + 1) (fun i h1 h2 => hh i (Nat.le_of_succ_le h1) (e ▸ h2))]

section
variable {R : Type} (F : FFData R)

/-- **Any function agreeing with the advice-bit language below n tabulates the witness.** -/
theorem tab_of_agree (t q n : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 : List Bool) (hy : y0.length = n)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q))
    (hu : ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0)
    (g : Nat → Bool) (hg : ∀ i, i < n → g i = bitLB F t q G K A (advB A y0) n i) :
    genO g 0 n = y0 := by
  rw [genO_congr_lt g (fun i => bitLB F t q G K A (advB A y0) n i) n 0
    (fun i _ h2 => hg i (by rw [Nat.zero_add] at h2; exact h2))]
  exact tab_bitLB F t q n hq G K A y0 hy hK hu

end

end LibAccLBitHall

#print axioms LibAccLBitHall.genO_congr_lt
#print axioms LibAccLBitHall.tab_of_agree
