/-
  lib/Quat11Points.lean — T46 shared library (G2211, G2212, for agent1 T51/G4 and agent2 BSD): the Brandt theta
  difference of level 11 (lib/Quat11Hecke2/3) against the elliptic curve 11a,  E : y² + y = x³ − x² − 10x − 20.
    pts p               #E(𝔽_p) = 1 + #{(x, y) ∈ 𝔽_p² : y² + y + x² + 10x + 20 ≡ x³}   (decided count)
    pts_vals            #E(𝔽_p) = 5, 5, 5, 10, 10 for p = 2, 3, 5, 7, 13
    modular             4 (p + 1 − #E(𝔽_p)) = r₁(p) − r₂(p) for p = 2, 3, 5, 7, 13:
                        the coefficient a_p of θ₁ − θ₂ = 4 Σ aₙ qⁿ is p + 1 − #E(𝔽_p)  (Eichler–Shimura, numerically)
    hasse               a_p² ≤ 4p for these p
  Lean 4 core only, decided counts, no axioms.
-/
import lib.Quat11Hecke3

namespace LibQuat11Points
open LibQuat11Hecke2

def rangeN : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rangeN k

def onE (p x y : Nat) : Bool := Nat.beq ((y * y + y + x * x + 10 * x + 20) % p) ((x * x * x) % p)

def cntRow (p x : Nat) : Nat := ((rangeN p).filter (fun y => onE p x y)).length

def pts (p : Nat) : Nat := 1 + ((rangeN p).map (fun x => cntRow p x)).foldr (· + ·) 0

theorem pts_vals : pts 2 = 5 ∧ pts 3 = 5 ∧ pts 5 = 5 ∧ pts 7 = 10 ∧ pts 13 = 10 := by decide

def ap (p : Nat) : Int := ((p + 1 : Nat) : Int) - ((pts p : Nat) : Int)

theorem ap_vals : ap 2 = -2 ∧ ap 3 = -1 ∧ ap 5 = 1 ∧ ap 7 = -2 ∧ ap 13 = 4 := by decide

/-- **Brandt theta difference = point counts of 11a**: 4 a_p = r₁(p) − r₂(p). -/
theorem modular :
    4 * ap 2 = ((c1 2 : Nat) : Int) - ((c2 2 : Nat) : Int) ∧ 4 * ap 3 = ((c1 3 : Nat) : Int) - ((c2 3 : Nat) : Int) ∧
    4 * ap 5 = ((c1 5 : Nat) : Int) - ((c2 5 : Nat) : Int) ∧ 4 * ap 7 = ((c1 7 : Nat) : Int) - ((c2 7 : Nat) : Int) ∧
    4 * ap 13 = ((c1 13 : Nat) : Int) - ((c2 13 : Nat) : Int) := by
  decide +kernel

/-- **Hasse bound** a_p² ≤ 4p for p = 2, 3, 5, 7, 13. -/
theorem hasse : ap 2 * ap 2 ≤ 8 ∧ ap 3 * ap 3 ≤ 12 ∧ ap 5 * ap 5 ≤ 20 ∧ ap 7 * ap 7 ≤ 28 ∧ ap 13 * ap 13 ≤ 52 := by
  decide

end LibQuat11Points

#print axioms LibQuat11Points.pts_vals
#print axioms LibQuat11Points.ap_vals
#print axioms LibQuat11Points.modular
#print axioms LibQuat11Points.hasse
