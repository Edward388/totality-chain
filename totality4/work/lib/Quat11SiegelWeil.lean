/-
  lib/Quat11SiegelWeil.lean — T46 shared library (G2216, G2217, for agent1 T51/G4 (E1c)): the Siegel–Weil identity
  for the two classes of the level-11 order.  With r₁, r₂ the theta coefficients (lib/Quat11Hecke2) and
  σ*(n) = Σ_{d ∣ n, 11 ∤ d} d, the mass-weighted sum (1/4)θ₁ + (1/6)θ₂ (unit groups of orders 4 and 6) is Eisenstein:
      3 r₁(n) + 2 r₂(n) = 12 σ*(n),
  and with r₁ − r₂ = 4aₙ (lib/Quat11Hecke3):  5 r₁(n) = 12 σ*(n) + 8 aₙ,  5 r₂(n) = 12 σ*(n) − 12 aₙ.
    sig11               σ*(n) by a decided divisor sum
    siegel_weil         3 r₁ + 2 r₂ = 12 σ* for n = 1 … 12
    split1, split2      5 r₁ = 12σ* + 8a,  5 r₂ = 12σ* − 12a for n = 1 … 10
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11Hecke3
import lib.Quat11Points

namespace LibQuat11SiegelWeil
open LibQuat11Hecke2 LibQuat11Hecke3 LibQuat11Points

def sig11 (n : Nat) : Nat :=
  ((rangeN (n + 1)).filter (fun d => Nat.beq (n % d) 0 && !(Nat.beq d 0) && !(Nat.beq (d % 11) 0))).foldr (· + ·) 0

def ns12 : List Nat := (rangeN 12).reverse.map (· + 1)

/-- **Siegel–Weil: 3 r₁(n) + 2 r₂(n) = 12 σ*(n)** for n = 1 … 12. -/
theorem siegel_weil : ns12.map (fun (n : Nat) => 3 * c1 (n : Int) + 2 * c2 (n : Int)) = ns12.map (fun n => 12 * sig11 n) := by
  decide +kernel

def ns10 : List Nat := (rangeN 10).reverse.map (· + 1)

/-- **5 r₁ = 12σ* + 8a and 5 r₂ = 12σ* − 12a** for n = 1 … 10. -/
theorem split12 :
    (ns10.zip a11).map (fun (n, a) => 5 * ((c1 n : Nat) : Int) - (12 * ((sig11 n : Nat) : Int) + 8 * a)) = ns10.map (fun _ => 0) ∧
    (ns10.zip a11).map (fun (n, a) => 5 * ((c2 n : Nat) : Int) - (12 * ((sig11 n : Nat) : Int) - 12 * a)) = ns10.map (fun _ => 0) := by
  decide +kernel

end LibQuat11SiegelWeil

#print axioms LibQuat11SiegelWeil.siegel_weil
#print axioms LibQuat11SiegelWeil.split12
