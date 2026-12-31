/-
  lib/CMRepCount.lean — T46 shared library (G2272, for agent1 T48/T50 and agent2 (class number one, exact counts)):
  the representation numbers of the principal form of discriminant −d for the six class-number-one fields
  d = 7, 11, 19, 43, 67, 163:
      r_d(n) = #{(u, v) : u² + uv + ((1+d)/4)v² = n} = 2 Σ_{e ∣ n} χ₋d(e),   χ₋d(e) = (e/d)  (Legendre symbol mod d)
  (units ±1; one ideal class), checked for 1 ≤ n ≤ 100 (box |u|, |v| ≤ 25).
    rep d n      the representation count,  chiL d e   (e/d) ∈ {0, ±1} by squares mod d,  divSum d n = Σ_{e∣n} χ₋d(e)
    rep_all      rep d n = 2 divSum d n for the six d and n ≤ 100
  Lean 4 core only, decided, no axioms.
-/
import lib.CMSignAll

namespace LibCMRepCount
open LibQuat11Points LibCMSignAll

def box25 : List (Int × Int) :=
  (rangeN 51).foldr (fun (i : Nat) acc => (rangeN 51).map (fun (j : Nat) => ((i : Int) - 25, (j : Int) - 25)) ++ acc) []

def rep (d n : Nat) : Nat :=
  (box25.filter (fun π => decide (π.1 * π.1 + π.1 * π.2 + (((1 + d) / 4 : Nat) : Int) * π.2 * π.2 = (n : Int)))).length

def chiL (d e : Nat) : Int := if e % d = 0 then 0 else if sqB d (e : Int) then 1 else -1

def divSum (d n : Nat) : Int :=
  (((rangeN (n + 1)).filter (fun e => !(decide (e = 0)) && decide (n % e = 0))).map (chiL d)).foldr (· + ·) 0

def repOK (d : Nat) : Bool := ((rangeN 101).filter (fun n => !(decide (n = 0)))).all
  (fun n => decide (((rep d n : Nat) : Int) = 2 * divSum d n))

theorem r7 : repOK 7 = true := by decide +kernel
theorem r11 : repOK 11 = true := by decide +kernel
theorem r19 : repOK 19 = true := by decide +kernel
theorem r43 : repOK 43 = true := by decide +kernel
theorem r67 : repOK 67 = true := by decide +kernel
theorem r163 : repOK 163 = true := by decide +kernel

/-- **r_d(n) = 2 Σ_{e∣n} (e/d)** for the six class-number-one fields and 1 ≤ n ≤ 100. -/
theorem rep_all : repOK 7 = true ∧ repOK 11 = true ∧ repOK 19 = true ∧ repOK 43 = true ∧ repOK 67 = true ∧
    repOK 163 = true := ⟨r7, r11, r19, r43, r67, r163⟩

end LibCMRepCount

#print axioms LibCMRepCount.rep_all

#print axioms LibCMRepCount.r7
#print axioms LibCMRepCount.r11
#print axioms LibCMRepCount.r19
#print axioms LibCMRepCount.r43
#print axioms LibCMRepCount.r67
#print axioms LibCMRepCount.r163
