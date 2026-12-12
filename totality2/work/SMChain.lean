/-
  SMChain.lean
  Standard Model numbers (links 62-64).

  Lean 4 core plus FTAChain, FrobChain and DefectChain (`sum_C`).
  Concrete numbers are checked with `rfl`; the general count uses `sum_C`.
  No omega / simp / ring / decide / norm_num / linarith.

  Proved here:
    gauge_dim          dim U(1) + dim SU(2) + dim SU(3) = 1 + 3 + 8 = 12
    su_dims            dim SU(n) = n^2 - 1 for n = 2, 3
    g2_minus_s6        dim G2 - dim S^6 = 14 - 6 = 8 = dim SU(3)
    charge_mult        multiplicity of N ∈ {0,1,2,3} is C 3 N = 1, 3, 3, 1
    charge_total       Σ_N C 3 N = 2^3 (from sum_C)
    charge_total_8     ... = 8
    anomaly_linear     Σ m·(6Y) = 0
    anomaly_cubic      Σ m·(6Y)^3 = 0
    anomaly_su3        2·1 + (-4) + 2 = 0
    anomaly_su2        3·1 + (-3) = 0
-/
import DefectChain

namespace SMChain
open FTAChain FrobChain DefectChain

/-! ## Gauge dimensions -/

def dimSU (n : Nat) : Nat := n * n - 1
def dimU1 : Nat := 1
def dimG2 : Nat := 14
def dimS6 : Nat := 6

theorem su_dims : dimSU 2 = 3 ∧ dimSU 3 = 8 := ⟨rfl, rfl⟩

theorem gauge_dim : dimU1 + dimSU 2 + dimSU 3 = 12 := rfl

theorem g2_minus_s6 : dimG2 - dimS6 = 8 ∧ dimG2 - dimS6 = dimSU 3 := ⟨rfl, rfl⟩

/-! ## Charges in one generation -/

/-- Multiplicity of charge level N ∈ {0,1,2,3}. -/
def mult (N : Nat) : Nat := C 3 N

theorem charge_mult : mult 0 = 1 ∧ mult 1 = 3 ∧ mult 2 = 3 ∧ mult 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Σ_{N=0}^{3} C 3 N = 2^3**, from the general `sum_C`. -/
theorem charge_total : sumTo 4 mult = 2 ^ 3 := sum_C 3

theorem charge_total_8 : sumTo 4 mult = 8 := charge_total

/-! ## Anomaly cancellation -/

/-- One generation as a table of (multiplicity m, 6Y). -/
def table : List (Int × Int) := [(6, 1), (3, -4), (3, 2), (2, -3), (1, 6)]

def sumLin : List (Int × Int) → Int
  | [] => 0
  | (m, y) :: t => m * y + sumLin t

def sumCube : List (Int × Int) → Int
  | [] => 0
  | (m, y) :: t => m * y ^ 3 + sumCube t

theorem anomaly_linear : sumLin table = 0 := rfl

theorem anomaly_cubic : sumCube table = 0 := rfl

theorem anomaly_su3 : (2 : Int) * 1 + (-4) + 2 = 0 := rfl

theorem anomaly_su2 : (3 : Int) * 1 + (-3) = 0 := rfl

end SMChain

#print axioms SMChain.su_dims
#print axioms SMChain.gauge_dim
#print axioms SMChain.g2_minus_s6
#print axioms SMChain.charge_mult
#print axioms SMChain.charge_total
#print axioms SMChain.charge_total_8
#print axioms SMChain.anomaly_linear
#print axioms SMChain.anomaly_cubic
#print axioms SMChain.anomaly_su3
#print axioms SMChain.anomaly_su2
