/-
  lib/acc/AccUnitWire.lean — T46 shared library, P vs NP cell 5' (round 1300, unit route for W66, incidences vs wires).
  degU_le: the number of small gates meeting a unit is at most the number of wires of those gates into the unit's
  positions (sumDeg). sumDegU_le: summed over a list of units, at most the wires into the concatenated positions
  (catU). So the incidence term of AccUnitDeg.unit_count is bounded by the small-gate wires into the units.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitDeg
namespace LibAccUnitWire
open LibAccIndepGreedy (rd cnt deg sumDeg)
open LibAccUnitPick (zlB)
open LibAccUnitDeg (degU sumDegU)

/-- Positions of the units of l, concatenated. -/
def catU (U : Nat → LibAccUnitCirc.Unit) : List Nat → List Nat
  | [] => []
  | q :: l => (U q).1 ++ catU U l

theorem sumDeg_cons (ws : List Nat) (c : Nat) (G : List (List Nat × Nat)) :
    ∀ ps : List Nat, sumDeg ((ws, c) :: G) ps = cnt (rd ws) ps + sumDeg G ps
  | [] => rfl
  | q :: ps => by
    show cond (rd ws q) (deg G q + 1) (deg G q) + sumDeg ((ws, c) :: G) ps = cond (rd ws q) (cnt (rd ws) ps + 1) (cnt (rd ws) ps) + (deg G q + sumDeg G ps)
    rw [sumDeg_cons ws c G ps]
    cases rd ws q
    · show deg G q + (cnt (rd ws) ps + sumDeg G ps) = cnt (rd ws) ps + (deg G q + sumDeg G ps); lib_nat
    · show deg G q + 1 + (cnt (rd ws) ps + sumDeg G ps) = cnt (rd ws) ps + 1 + (deg G q + sumDeg G ps); lib_nat

theorem cnt_pos (ws : List Nat) : ∀ ps : List Nat, zlB ws ps = false → 1 ≤ cnt (rd ws) ps
  | [], h => Bool.noConfusion h
  | i :: ps, h => by
    show 1 ≤ cond (rd ws i) (cnt (rd ws) ps + 1) (cnt (rd ws) ps)
    cases e : Nat.beq (LibAccSqAdd.wAt ws i) 0
    · have : rd ws i = true := by unfold rd; rw [e]; rfl
      rw [this]; exact Nat.succ_le_succ (Nat.zero_le _)
    · have h' : (Nat.beq (LibAccSqAdd.wAt ws i) 0 && zlB ws ps) = false := h
      rw [e] at h'
      have ih := cnt_pos ws ps h'
      cases rd ws i
      · exact ih
      · exact Nat.le_succ_of_le ih

theorem degU_le (ps : List Nat) : ∀ G : List (List Nat × Nat), degU G ps ≤ sumDeg G ps
  | [] => by
    show 0 ≤ sumDeg [] ps
    exact Nat.zero_le _
  | (ws, c) :: G => by
    have ih := degU_le ps G
    show cond (!zlB ws ps) (degU G ps + 1) (degU G ps) ≤ sumDeg ((ws, c) :: G) ps
    rw [sumDeg_cons]
    cases e : zlB ws ps
    · show degU G ps + 1 ≤ cnt (rd ws) ps + sumDeg G ps
      rw [Nat.add_comm (degU G ps) 1]; exact Nat.add_le_add (cnt_pos ws ps e) ih
    · show degU G ps ≤ cnt (rd ws) ps + sumDeg G ps
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem sumDeg_app (G : List (List Nat × Nat)) (qs : List Nat) : ∀ ps : List Nat, sumDeg G (ps ++ qs) = sumDeg G ps + sumDeg G qs
  | [] => (Nat.zero_add _).symm
  | p :: ps => by
    show deg G p + sumDeg G (ps ++ qs) = deg G p + sumDeg G ps + sumDeg G qs
    rw [sumDeg_app G qs ps, Nat.add_assoc]

/-- **sumDegU_le.** -/
theorem sumDegU_le (G : List (List Nat × Nat)) (U : Nat → LibAccUnitCirc.Unit) :
    ∀ l : List Nat, sumDegU G U l ≤ sumDeg G (catU U l)
  | [] => Nat.le_refl 0
  | q :: l => by
    show degU G (U q).1 + sumDegU G U l ≤ sumDeg G ((U q).1 ++ catU U l)
    rw [sumDeg_app]; exact Nat.add_le_add (degU_le (U q).1 G) (sumDegU_le G U l)

end LibAccUnitWire

#print axioms LibAccUnitWire.sumDeg_cons
#print axioms LibAccUnitWire.cnt_pos
#print axioms LibAccUnitWire.degU_le
#print axioms LibAccUnitWire.sumDeg_app
#print axioms LibAccUnitWire.sumDegU_le
