/-
  lib/Quat11Cong5.lean — T46 shared library (G2222, G2223, for agent1 T51/G4 and agent2 BSD (11a)):
  Hecke relations of the level-11 newform coefficients and the Eisenstein congruence modulo 5.
    mult              a₆ = a₂a₃, a₁₀ = a₂a₅, a₄ = a₂² − 2, a₉ = a₃² − 3, a₈ = a₂a₄ − 2a₂  (coefficients of lib/Quat11Hecke3)
    cong_of_split     5r = 12s + 8a  ⇒  a − s = 5(2r − 5s − 3a)   (any integers; the Siegel–Weil split forces a ≡ s mod 5)
    cong5_mod         aₙ ≡ σ*(n) (mod 5) for n = 1 … 10 (the congruence that lib/Quat11SiegelWeil.split12 forces)
    pts_cong5         #E(𝔽_p) ≡ 0 (mod 5) for p = 2, 3, 5, 7, 13 (the rational 5-torsion of 11a)
  Lean 4 core only, no axioms.
-/
import lib.Quat11SiegelWeil
import lib.IntRing

namespace LibQuat11Cong5
open LibQuat11Hecke2 LibQuat11Hecke3 LibQuat11Points LibQuat11SiegelWeil

/-- the n-th coefficient (1-based) of the list a11 -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, k + 1 => nth l k

def an (n : Nat) : Int := nth a11 (n - 1)

/-- **Hecke relations** among the first ten coefficients of the newform of level 11. -/
theorem mult : an 6 = an 2 * an 3 ∧ an 10 = an 2 * an 5 ∧ an 4 = an 2 * an 2 - 2 ∧
    an 9 = an 3 * an 3 - 3 ∧ an 8 = an 2 * an 4 - 2 * an 2 := by decide +kernel

/-- **5r = 12s + 8a forces a ≡ s (mod 5)**, with the quotient written out. -/
theorem cong_of_split {r s a : Int} (h : 5 * r = 12 * s + 8 * a) : a - s = 5 * (2 * r - 5 * s - 3 * a) := by
  have e : 5 * (2 * r - 5 * s - 3 * a) = 2 * (5 * r) - 25 * s - 15 * a := by lib_int
  rw [e, h]; lib_int

/-- **Eisenstein congruence aₙ ≡ σ*(n) (mod 5)** for n = 1 … 10 (forced by split12 through cong_of_split). -/
theorem cong5_mod : (ns10.zip a11).map (fun (n, a) => (a - ((sig11 n : Nat) : Int)) % 5) = ns10.map (fun _ => 0) := by
  decide

/-- **#E(𝔽_p) ≡ 0 (mod 5)** for the curve 11a and p = 2, 3, 5, 7, 13. -/
theorem pts_cong5 : pts 2 % 5 = 0 ∧ pts 3 % 5 = 0 ∧ pts 5 % 5 = 0 ∧ pts 7 % 5 = 0 ∧ pts 13 % 5 = 0 := by decide

end LibQuat11Cong5

#print axioms LibQuat11Cong5.mult
#print axioms LibQuat11Cong5.cong_of_split
#print axioms LibQuat11Cong5.cong5_mod
#print axioms LibQuat11Cong5.pts_cong5
