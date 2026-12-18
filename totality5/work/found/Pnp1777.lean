/-
  T330 piece 1777. found/Pnp1777 -- the block-0 check with node 0 outside J (route (a)-2, PNP_MAP note
  91 progress 428, completeness step H7-g2): the zero node check (Pnp1484, Pnp1485) makes the own
  cells of node 0 zero bits, which decode to unknown cells, while the true block-0 value of the delayed
  run has empty outputs (Pnp1775); so node 0 is kept outside the set J (jOff), its value then comes
  from the witness list and is the true constant, and the table cells of node 0 matter only through
  reads. With J 0 = false the block-0 check Z0 (Pnp1771) is the one skeleton fact H 1 = (F 0 []).2
  (z0_off), which for the delayed run is the (0, 0) skeleton.

  jOff, jOff_zero, jOff_succ, z0_off.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1771

namespace Found.Pnp1777

set_option autoImplicit false

open Found.Pnp752 (V2)
open Found.Pnp1771 (Z0 v0)

/-- The set J with node 0 taken out. -/
def jOff (J : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | u + 1 => J (u + 1)

theorem jOff_zero (J : Nat -> Bool) : jOff J 0 = false := rfl

theorem jOff_succ (J : Nat -> Bool) (u : Nat) : jOff J (u + 1) = J (u + 1) := rfl

theorem z0_off (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (hJ : J 0 = false) (g : Nat -> V2)
    (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N : Nat) (hN : 1 <= N)
    (hsk : H 1 = (F 0 []).2) : Z0 F J g H Acc N := by
  have hv : v0 F J g = F 0 [] := by
    show (match J 0 with | true => g 0 | false => F 0 []) = F 0 []
    rw [hJ]
  refine ⟨fun h => absurd (hJ.symm.trans h) (fun e => Bool.noConfusion e), fun _ => ?_, fun e => ?_⟩
  · rw [hv]
    exact hsk
  · rw [<- e] at hN
    exact absurd hN (Nat.not_succ_le_zero 0)

end Found.Pnp1777

#print axioms Found.Pnp1777.jOff_zero
#print axioms Found.Pnp1777.jOff_succ
#print axioms Found.Pnp1777.z0_off
