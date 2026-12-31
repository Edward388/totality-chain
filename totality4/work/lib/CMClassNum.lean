/-
  lib/CMClassNum.lean — T46 shared library (G2273, G2275, for agent1 T48/T50 and agent2): exact counts for the six
  class-number-one fields ℚ(√−d), d = 7, 11, 19, 43, 67, 163.
    classNum      Dirichlet's class number formula for prime d ≡ 3 (mod 4), d > 3:  h = −(1/d) Σ_{0<a<d} a·(a/d) = 1,
                  i.e. Σ_{a<d} a·(a/d) = −d
    normCount     the number of normalized α (α ≡ nonzero square mod √−d, lib/CMSignAll) of norm n equals Σ_{e∣n} (e/d)
                  for 1 ≤ n ≤ 60, d ∤ n — one generator per ideal (half of lib/CMRepCount's 2Σ, units ±1)
  Lean 4 core only, decided, no axioms.
-/
import lib.CMRepCount
import lib.CMTheta7

namespace LibCMClassNum
open LibQuat11Points LibCMSignAll LibCMRepCount LibCMTheta7

def wsum (d : Nat) : Int := ((rangeN d).map (fun (a : Nat) => (a : Int) * chiL d a)).foldr (· + ·) 0

/-- **h(−d) = 1 by Dirichlet's formula** for d = 7, 11, 19, 43, 67, 163. -/
theorem classNum : wsum 7 = -7 ∧ wsum 11 = -11 ∧ wsum 19 = -19 ∧ wsum 43 = -43 ∧ wsum 67 = -67 ∧ wsum 163 = -163 := by
  decide +kernel

def normN (d n : Nat) : Nat :=
  (box12.filter (fun π => decide (π.1 * π.1 + π.1 * π.2 + (((1 + d) / 4 : Nat) : Int) * π.2 * π.2 = (n : Int)) &&
    sqB d (π.1 + (((d + 1) / 2 : Nat) : Int) * π.2))).length

def countOK (d : Nat) : Bool := ((rangeN 61).filter (fun n => !(decide (n = 0)) && !(decide (n % d = 0)))).all
  (fun n => decide (((normN d n : Nat) : Int) = divSum d n))

theorem n7 : countOK 7 = true := by decide +kernel
theorem n11 : countOK 11 = true := by decide +kernel
theorem n19 : countOK 19 = true := by decide +kernel
theorem n43 : countOK 43 = true := by decide +kernel
theorem n67 : countOK 67 = true := by decide +kernel
theorem n163 : countOK 163 = true := by decide +kernel

/-- **#{normalized α : N α = n} = Σ_{e∣n} (e/d)** (n ≤ 60, d ∤ n) for the six fields. -/
theorem normCount : countOK 7 = true ∧ countOK 11 = true ∧ countOK 19 = true ∧ countOK 43 = true ∧
    countOK 67 = true ∧ countOK 163 = true := ⟨n7, n11, n19, n43, n67, n163⟩

end LibCMClassNum

#print axioms LibCMClassNum.classNum
#print axioms LibCMClassNum.normCount

#print axioms LibCMClassNum.n7
#print axioms LibCMClassNum.n11
#print axioms LibCMClassNum.n19
#print axioms LibCMClassNum.n43
#print axioms LibCMClassNum.n67
#print axioms LibCMClassNum.n163
