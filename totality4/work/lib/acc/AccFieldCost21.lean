/-
  lib/acc/AccFieldCost21.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F21: the layer bound list
  bdOf E Gl of the build. Per layer it computes dE k E (E steps, step i one power pp (k+1) i of i products and one
  product and one sum: i + 2), then Eb by one product and two comparisons, then BP = (8F(k+1))^Eb by repeated squaring
  (2·depth Eb products, charged with depth Eb ≤ Z) plus 3 products for the base and one list step:
      dEc E ≤ E·(E + 2)                                                                          (dEc_le)
      bdCost E Gl ≤ |Gl|·(E·(E + 2) + 2Z + 8)    when every Eb met has depth ≤ Z                  (bdCost_le)
    dEc, dEc_le, bdE, bdCost, bdOK, bdCost_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost20

namespace LibAccFieldCost21
open LibAccTopMajC LibAccLayerDeg LibAccAmpDepth

/-- the counted dE k E: step i costs i + 2. -/
def dEc : Nat → Nat
  | 0 => 0
  | i + 1 => dEc i + (i + 2)

theorem dEc_le : ∀ E, dEc E ≤ E * (E + 2)
  | 0 => Nat.le_refl 0
  | E + 1 => by
    show dEc E + (E + 2) ≤ (E + 1) * (E + 1 + 2)
    have e : (E + 1) * (E + 1 + 2) = E * (E + 2) + (E + 2) + (E + 1) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right (dEc_le E) _) (Nat.le_add_right _ _)

/-- the charged cost of one bound entry. -/
def bdE (k t E : Nat) : Nat := dEc E + 3 + 2 * depth (Eb k t E) + 5

/-- the charged cost of bdOf, following its recursion. -/
def bdCost (E : Nat) : GL → Nat
  | [] => 0
  | (_, k, _, t) :: Gl => bdE k t E + bdCost E Gl

/-- every Eb met has depth ≤ Z. -/
def bdOK (E Z : Nat) : GL → Prop
  | [] => True
  | (_, k, _, t) :: Gl => depth (Eb k t E) ≤ Z ∧ bdOK E Z Gl

/-- **The bound list in the build.** -/
theorem bdCost_le (E Z : Nat) : ∀ Gl : GL, bdOK E Z Gl → bdCost E Gl ≤ Gl.length * (E * (E + 2) + 2 * Z + 8)
  | [], _ => Nat.zero_le _
  | (_, k, _, t) :: Gl, h => by
    show bdE k t E + bdCost E Gl ≤ (Gl.length + 1) * (E * (E + 2) + 2 * Z + 8)
    rw [Nat.succ_mul]
    have h1 : bdE k t E ≤ E * (E + 2) + 2 * Z + 8 := by
      unfold bdE
      have a := Nat.add_le_add (Nat.add_le_add_right (dEc_le E) 3) (Nat.mul_le_mul_left 2 h.1)
      refine Nat.le_trans (Nat.add_le_add_right a 5) (Nat.le_of_eq ?_)
      generalize E * (E + 2) = x; lib_nat
    exact Nat.le_trans (Nat.add_le_add h1 (bdCost_le E Z Gl h.2)) (Nat.le_of_eq (Nat.add_comm _ _))

end LibAccFieldCost21

#print axioms LibAccFieldCost21.dEc_le
#print axioms LibAccFieldCost21.bdCost_le
