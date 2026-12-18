/-
  T330 piece 1659. found/Pnp1659 -- honest skip fields of a window record (route (a)-2, PNP_MAP note
  91 progress 304, completeness step H5b-3b): the two skip checks skZ0 (Pnp1408) and skZ1 (Pnp1409) of
  a record accept at once when the claim flag is off, and when it is on they ask for a selector bit d
  with the high part of the window one of the two neighbouring high parts of the source (same length).
  Given such a d, the honest selector field d :: 0^(W-1) and the honest skip field low ++ d :: 0^j
  (respectively 0^s ++ d :: 0^j) of width W make the checks accept (sk0_fields, sk1_fields).

  len_app, sk0_fields, sk1_fields.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1426
import found.Pnp1449
import found.Pnp1651

namespace Found.Pnp1659

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1352 (zB)
open Found.Pnp1374 (len_zB)
open Found.Pnp1372 (bitN)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)
open Found.Pnp1449 (le_ex)

theorem len_app : forall (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add b.length).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app a b, Nat.succ_add]

theorem e_w (s j : Nat) : s + j + 1 = s + (j + 1) := rfl

/-- Honest selector and skip fields for the first skip check. -/
theorem sk0_fields (f : Bool) (rf h0 hi low : List Bool) (W : Nat) (hW : low.length + 1 <= W)
    (h : f = true -> Exists fun d => hi.length = h0.length /\ binV hi = binV h0 + bitN d) :
    Exists fun D : List Bool => Exists fun kb : List Bool => D.length = W /\ kb.length = W /\
      skZ0 (f :: rf) D h0 hi low kb = true := by
  obtain ⟨j, hj⟩ := le_ex hW
  cases f with
  | false => exact ⟨zB W, zB W, len_zB W, len_zB W, rfl⟩
  | true =>
    obtain ⟨d, hl, hv⟩ := h rfl
    refine ⟨d :: zB (low.length + j), low ++ d :: zB j, ?_, ?_, Found.Pnp1426.skZ0_comp rf d _ h0 hi low j hl hv⟩
    · show (zB (low.length + j)).length + 1 = W
      rw [len_zB, hj, Nat.add_assoc]; exact Found.Pnp1651.succ_add' _ _
    · rw [len_app, hj]
      show low.length + ((zB j).length + 1) = low.length + 1 + j
      rw [len_zB]; exact Found.Pnp1651.succ_add' _ _

/-- Honest selector and skip fields for the second skip check. -/
theorem sk1_fields (f : Bool) (rf hi hi1 low : List Bool) (W : Nat) (hW : low.length + 1 <= W)
    (h : f = true -> Exists fun d => hi1.length = hi.length /\ binV hi1 = binV hi + bitN (!d)) :
    Exists fun D : List Bool => Exists fun kb : List Bool => D.length = W /\ kb.length = W /\
      skZ1 (f :: rf) D hi hi1 low kb = true := by
  obtain ⟨j, hj⟩ := le_ex hW
  cases f with
  | false => exact ⟨zB W, zB W, len_zB W, len_zB W, rfl⟩
  | true =>
    obtain ⟨d, hl, hv⟩ := h rfl
    refine ⟨d :: zB (low.length + j), zB low.length ++ d :: zB j, ?_, ?_, Found.Pnp1426.skZ1_comp rf d _ hi hi1 low j hl hv⟩
    · show (zB (low.length + j)).length + 1 = W
      rw [len_zB, hj, Nat.add_assoc]; exact Found.Pnp1651.succ_add' _ _
    · rw [len_app, hj, len_zB]
      show low.length + ((zB j).length + 1) = low.length + 1 + j
      rw [len_zB]; exact Found.Pnp1651.succ_add' _ _

end Found.Pnp1659

#print axioms Found.Pnp1659.len_app
#print axioms Found.Pnp1659.e_w
#print axioms Found.Pnp1659.sk0_fields
#print axioms Found.Pnp1659.sk1_fields
