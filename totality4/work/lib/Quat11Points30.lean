/-
  lib/Quat11Points30.lean — T46 shared library (G2213, for agent1 T51/G4 and agent2 BSD): the first 30 coefficients
  of the Brandt theta difference of level 11 and the point counts of 11a (E : y² + y = x³ − x² − 10x − 20) at all
  good primes p ≤ 29.
    e1, e2              r₁(n), r₂(n) from proved complete lists with larger boxes (12·60 < 11·9², 12·30 < 11·6²)
    newform30           (r₁(n) − r₂(n)) / 4 = aₙ(11a) for n = 1 … 30 (blocks newformA, B, C)
    modular29           4 (p + 1 − #E(𝔽_p)) = r₁(p) − r₂(p) for p = 2, 3, 5, 7, 13, 17, 19, 23, 29
  Lean 4 core only, decided counts (heavy: checked on Kamiak), no axioms.
-/
import lib.Quat11Points

namespace LibQuat11Points30
open LibQuat11Enum LibQuat11ThetaJ LibQuat11Points

def e1 (n : Int) : Nat := (normL n 5).length
def e2 (n : Int) : Nat := (rJ (2 * n) 8).length

def a30 : List Int :=
  [1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2, 2, -2, -1, 0, -4, -8, 5, -4, 0, 2]

def ns30 : List Nat := (rangeN 30).reverse.map (· + 1)


def dif (l : List Nat) : List Int := l.map fun (n : Nat) => ((e1 (n : Int) : Nat) : Int) - ((e2 (n : Int) : Nat) : Int)

def blk (k : Nat) : List Nat := (rangeN 10).reverse.map (· + (10 * k + 1))

set_option maxHeartbeats 0 in
theorem newformA : dif (blk 0) = [1, -2, -1, 2, 1, 2, -2, 0, -2, -2].map (fun a => 4 * a) := by decide +kernel

set_option maxHeartbeats 0 in
theorem newformB : dif (blk 1) = [1, -2, 4, 4, -1, -4, -2, 4, 0, 2].map (fun a => 4 * a) := by decide +kernel

set_option maxHeartbeats 0 in
theorem newformC : dif (blk 2) = [2, -2, -1, 0, -4, -8, 5, -4, 0, 2].map (fun a => 4 * a) := by decide +kernel

/-- **θ₁ − θ₂ = 4 Σ aₙ(11a) qⁿ for n ≤ 30** (three blocks of ten coefficients). -/
theorem newform30 : dif (blk 0) = [1, -2, -1, 2, 1, 2, -2, 0, -2, -2].map (fun a => 4 * a) ∧
    dif (blk 1) = [1, -2, 4, 4, -1, -4, -2, 4, 0, 2].map (fun a => 4 * a) ∧
    dif (blk 2) = [2, -2, -1, 0, -4, -8, 5, -4, 0, 2].map (fun a => 4 * a) :=
  ⟨newformA, newformB, newformC⟩

def good : List Nat := [2, 3, 5, 7, 13, 17, 19, 23, 29]

set_option maxHeartbeats 0 in
/-- **4 (p + 1 − #E(𝔽_p)) = r₁(p) − r₂(p)** at the good primes p ≤ 29. -/
theorem modular29 :
    good.map (fun (p : Nat) => 4 * ap p) = good.map (fun (p : Nat) => ((e1 (p : Int) : Nat) : Int) - ((e2 (p : Int) : Nat) : Int)) := by
  decide +kernel

end LibQuat11Points30

#print axioms LibQuat11Points30.newform30
#print axioms LibQuat11Points30.modular29

#print axioms LibQuat11Points30.newformA
#print axioms LibQuat11Points30.newformB
#print axioms LibQuat11Points30.newformC
