/-
  ns/QuadBd.lean — T37 goal NS-CN1c-9e4a (size of a quadratic form on a box): if |b_ij| <= B_ij, |l_i| <= Bl_i and
  |c_i| <= ρ for i, j < m, then
    |quadF m b l c| <= Σ_i Σ_j B_ij ρ ρ + Σ_i Bl_i ρ,
  as a two-sided bound BdLip.Bd. With ns/DualM.dual_mfield this bounds every dual coordinate P'_q(c) on the box,
  the constant that the linear extension ns/GridExt adds to the acute bound.
    quad_bd    the statement
  Lean 4 core plus ns/BdLip. Proofs by hand.
-/
import ns.BdLip

namespace QuadBd
open LibRat LibRing GalerkinQ AcuteSum BdLip

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **A quadratic form is bounded on a box.** -/
theorem quad_bd (m : Nat) (b : Nat → Nat → Q) (l c : Nat → Q) (B : Nat → Nat → Q) (Bl : Nat → Q) (ρ : Q)
    (hb : ∀ i j, i < m → j < m → Bd (b i j) (B i j)) (hl : ∀ i, i < m → Bd (l i) (Bl i))
    (hc : ∀ i, i < m → Bd (c i) ρ) :
    Bd (quadF m b l c) (A (sumQ (fun i => sumQ (fun j => M (B i j) (M ρ ρ)) m) m) (sumQ (fun i => M (Bl i) ρ) m)) := by
  apply bd_add
  · apply bd_sum
    intro i hi
    apply bd_sum
    intro j hj
    exact bd_mul _ _ _ _ (hb i j hi hj) (bd_mul _ _ _ _ (hc i hi) (hc j hj))
  · apply bd_sum
    intro i hi
    exact bd_mul _ _ _ _ (hl i hi) (hc i hi)

end QuadBd

#print axioms QuadBd.quad_bd
