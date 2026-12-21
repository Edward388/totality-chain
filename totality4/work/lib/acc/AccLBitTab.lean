/-
  lib/acc/AccLBitTab.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the witness is the table of
  the bit language. genO h s n lists h s, …, h (s+n−1); genO (bitAt y) 0 |y| = y (gen_bitAt); pointwise equal
  functions give equal tables (genO_congr). Under the advice condition of AdvDetG the table of the advice-bit
  language over i < n is the witness itself (tab_bitLB): an exact description of y0 by the formula G, the advice
  positions A and the bits advB A y0.
    genO, genO_shift, gen_bitAt, genO_congr, tab_bitLB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLChkPoly

namespace LibAccLBitTab
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccAdvice LibAccAmpLink LibAccAmpG LibAccLBitAdv LibAccFieldTable LibKumTower

def genO (h : Nat → Bool) : Nat → Nat → List Bool
  | _, 0 => []
  | s, n + 1 => h s :: genO h (s + 1) n

theorem genO_shift (a : Bool) (y : List Bool) : ∀ (n s : Nat), genO (bitAt (a :: y)) (s + 1) n = genO (bitAt y) s n
  | 0, _ => rfl
  | n + 1, s => by
    show bitAt y s :: genO (bitAt (a :: y)) (s + 1 + 1) n = bitAt y s :: genO (bitAt y) (s + 1) n
    rw [genO_shift a y n (s + 1)]

theorem gen_bitAt : ∀ y : List Bool, genO (bitAt y) 0 y.length = y
  | [] => rfl
  | a :: y => by
    show a :: genO (bitAt (a :: y)) (0 + 1) y.length = a :: y
    rw [genO_shift, gen_bitAt y]

theorem genO_congr (h h' : Nat → Bool) (hh : ∀ i, h i = h' i) : ∀ (n s : Nat), genO h s n = genO h' s n
  | 0, _ => rfl
  | n + 1, s => by
    show h s :: genO h (s + 1) n = h' s :: genO h' (s + 1) n
    rw [hh s, genO_congr h h' hh n (s + 1)]

section
variable {R : Type} (F : FFData R)

/-- **The witness is the table of the advice-bit language.** -/
theorem tab_bitLB (t q n : Nat) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (K : Nat) (A : List Nat)
    (y0 : List Bool) (hy : y0.length = n)
    (hK : K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t y0) w)) (cube q))
    (hu : ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0) :
    genO (fun i => bitLB F t q G K A (advB A y0) n i) 0 n = y0 := by
  rw [genO_congr _ (bitAt y0) (fun i => bitLB_eq F t q n hq G K A y0 hy hK hu i) n 0, ← hy]
  exact gen_bitAt y0

end

end LibAccLBitTab

#print axioms LibAccLBitTab.genO_shift
#print axioms LibAccLBitTab.gen_bitAt
#print axioms LibAccLBitTab.genO_congr
#print axioms LibAccLBitTab.tab_bitLB
