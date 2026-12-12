/-
  ns/Kuhn7.lean — T37 goal NS-CN1c-2 (fourth piece): labels and doors on configurations (b, ps, i) of the Kuhn
  triangulation. For a labelling ℓ of grid points, the label list of a configuration is ℓ along its vertex list
  (ns/Kuhn6.vl); the configuration is a door when its facet carries each label k < n exactly once (ns/Kuhn5.Door).
    labsOf, isDoor, sw                label list, door predicate, the door switch inside the simplex
    erase_map                         dropping entry i commutes with ℓ
    labs_len                          the label list has |ps| + 1 entries
    door_nb                           the facet-neighbour map nb keeps doors (same facet, ns/Kuhn6.facet_nb)
    door_sw, sw_sw                    the switch keeps doors and is an involution
  Lean 4 core plus ns/Kuhn5, ns/Kuhn6. Proofs by hand.
-/
import ns.Kuhn5
import ns.Kuhn6

namespace Kuhn7
open Kuhn3 Kuhn4 Kuhn5 Kuhn6

/-- The labels along the vertex list of a configuration. -/
def labsOf (ℓ : List Nat → Nat) (x : List Nat × List Nat × Nat) : List Nat := (vl x.1 x.2.1).map ℓ

/-- The configuration is a door: its facet carries each label k < n exactly once. -/
def isDoor (n : Nat) (ℓ : List Nat → Nat) (x : List Nat × List Nat × Nat) : Prop := Door n (labsOf ℓ x) x.2.2

/-- The door switch inside the simplex. -/
def sw (ℓ : List Nat → Nat) (x : List Nat × List Nat × Nat) : List Nat × List Nat × Nat :=
  (x.1, x.2.1, findOther (labsOf ℓ x) x.2.2)

theorem erase_map (ℓ : List Nat → Nat) : ∀ (L : List (List Nat)) (i : Nat), eraseN (L.map ℓ) i = (eraseG L i).map ℓ
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | v :: L, i + 1 => by
    show ℓ v :: eraseN (L.map ℓ) i = ℓ v :: (eraseG L i).map ℓ
    rw [erase_map ℓ L i]

theorem vl_len : ∀ (ps b : List Nat), (vl b ps).length = ps.length + 1
  | [], _ => rfl
  | _ :: ps, b => by
    show (vl _ ps).length + 1 = ps.length + 1 + 1
    rw [vl_len ps]

theorem map_len (ℓ : List Nat → Nat) : ∀ (L : List (List Nat)), (L.map ℓ).length = L.length
  | [] => rfl
  | _ :: L => by
    show (L.map ℓ).length + 1 = L.length + 1
    rw [map_len ℓ L]

theorem labs_len (ℓ : List Nat → Nat) (b ps : List Nat) (i : Nat) :
    (labsOf ℓ (b, ps, i)).length = ps.length + 1 := by
  show ((vl b ps).map ℓ).length = _
  rw [map_len, vl_len]

theorem facet_labels (ℓ : List Nat → Nat) (x : List Nat × List Nat × Nat) :
    eraseN (labsOf ℓ x) x.2.2 = (facet x).map ℓ :=
  erase_map ℓ (vl x.1 x.2.1) x.2.2

/-- **The facet-neighbour map keeps doors.** -/
theorem door_nb (n M : Nat) (ℓ : List Nat → Nat) (b ps : List Nat) (i : Nat) (hi : i ≤ ps.length)
    (hd : isDoor n ℓ (b, ps, i)) : isDoor n ℓ (nb M (b, ps, i)) := fun k hk => by
  show cnt k (eraseN (labsOf ℓ (nb M (b, ps, i))) (nb M (b, ps, i)).2.2) = 1
  rw [facet_labels, facet_nb M b ps i hi, ← facet_labels]
  exact hd k hk

/-- **The switch keeps doors.** -/
theorem door_sw (n : Nat) (ℓ : List Nat → Nat) (b ps : List Nat) (i : Nat) (hi : i ≤ ps.length)
    (hd : isDoor n ℓ (b, ps, i)) : isDoor n ℓ (sw ℓ (b, ps, i)) := by
  have hl : i < (labsOf ℓ (b, ps, i)).length := by
    rw [labs_len]; exact Nat.lt_succ_of_le hi
  exact door_other n (labsOf ℓ (b, ps, i)) i hl hd

/-- **The switch is an involution** and keeps the index in range. -/
theorem sw_sw (ℓ : List Nat → Nat) (b ps : List Nat) (i : Nat) (hi : i ≤ ps.length) :
    sw ℓ (sw ℓ (b, ps, i)) = (b, ps, i) ∧ (sw ℓ (b, ps, i)).2.2 ≤ ps.length := by
  have hl : i < (labsOf ℓ (b, ps, i)).length := by
    rw [labs_len]; exact Nat.lt_succ_of_le hi
  have o := other_inv_all (labsOf ℓ (b, ps, i)) i hl
  refine ⟨?_, ?_⟩
  · show (b, ps, findOther (labsOf ℓ (b, ps, findOther (labsOf ℓ (b, ps, i)) i))
        (findOther (labsOf ℓ (b, ps, i)) i)) = (b, ps, i)
    have e : labsOf ℓ (b, ps, findOther (labsOf ℓ (b, ps, i)) i) = labsOf ℓ (b, ps, i) := rfl
    rw [e, o.1]
  · have h2 := o.2.1
    rw [labs_len] at h2
    exact Nat.le_of_lt_succ h2

end Kuhn7

#print axioms Kuhn7.labsOf
#print axioms Kuhn7.isDoor
#print axioms Kuhn7.sw
#print axioms Kuhn7.erase_map
#print axioms Kuhn7.vl_len
#print axioms Kuhn7.map_len
#print axioms Kuhn7.labs_len
#print axioms Kuhn7.facet_labels
#print axioms Kuhn7.door_nb
#print axioms Kuhn7.door_sw
#print axioms Kuhn7.sw_sw
