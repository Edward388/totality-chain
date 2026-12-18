/-
  T330 piece 1671. found/Pnp1671 -- the eight honest fields of one window record (route (a)-2, PNP_MAP
  note 91 progress 320, completeness step H6c): given the cells the record check reads from y (the two
  claim cells, the window high chunk hi, low part low and length lb, the high chunks of the two
  sources), with the window no longer than one segment and the selector facts of Pnp1670, there are
  fields D0, D1, k0, k1, n1, n2, g, g3 of width W on which the first skip check, the three-way second
  skip check and the count check all accept (rec_fields). skA_fields: the honest skip field for a
  source two segments below.

  skA_fields, sk1t_fields, rec_fields.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1658
import found.Pnp1659
import found.Pnp1670

namespace Found.Pnp1671

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1352 (zB)
open Found.Pnp1354 (allF)
open Found.Pnp1374 (len_zB)
open Found.Pnp1371 (incB)
open Found.Pnp1372 (bitN)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)
open Found.Pnp1665 (skA)
open Found.Pnp1449 (le_ex)

/-- The honest skip field for a source two segments below. -/
theorem skA_fields (rf hi hi1 low : List Bool) (W : Nat) (hW : low.length + 2 <= W) (hc : incB hi1 hi = true) :
    Exists fun kb : List Bool => kb.length = W /\ skA (true :: rf) hi hi1 low kb = true := by
  obtain ⟨j, hj⟩ := le_ex hW
  refine ⟨zB (low.length + 1) ++ true :: zB j, ?_, Found.Pnp1670.skA_comp rf hi hi1 low j hc⟩
  rw [Found.Pnp1659.len_app, len_zB, hj]
  show low.length + 1 + ((zB j).length + 1) = low.length + 2 + j
  rw [len_zB, Nat.add_assoc, Nat.add_assoc, Nat.add_comm j 1, <- Nat.add_assoc 1 1 j]

/-- Honest fields for the three-way second skip check. -/
theorem sk1t_fields (f : Bool) (rf hi hi1 low n2 : List Bool) (W : Nat) (hW : low.length + 2 <= W)
    (h : f = true -> (Exists fun d => hi1.length = hi.length /\ binV hi1 = binV hi + bitN (!d)) \/ incB hi1 hi = true) :
    Exists fun D : List Bool => Exists fun kb : List Bool => D.length = W /\ kb.length = W /\
      (allF n2 || skZ1 (f :: rf) D hi hi1 low kb || skA (f :: rf) hi hi1 low kb) = true := by
  have hW1 : low.length + 1 <= W := Nat.le_trans (Nat.le_succ _) hW
  cases f with
  | false =>
    obtain ⟨D, kb, l1, l2, ok⟩ := Found.Pnp1659.sk1_fields false rf hi hi1 low W hW1 (fun e => Bool.noConfusion e)
    refine ⟨D, kb, l1, l2, ?_⟩
    rw [ok]; cases allF n2 <;> rfl
  | true =>
    cases h rfl with
    | inl hs =>
      obtain ⟨D, kb, l1, l2, ok⟩ := Found.Pnp1659.sk1_fields true rf hi hi1 low W hW1 (fun _ => hs)
      refine ⟨D, kb, l1, l2, ?_⟩
      rw [ok]; cases allF n2 <;> rfl
    | inr hc =>
      obtain ⟨kb, l2, ok⟩ := skA_fields rf hi hi1 low W hW hc
      refine ⟨zB W, kb, len_zB W, l2, ?_⟩
      rw [ok]; cases allF n2 <;> cases skZ1 (true :: rf) (zB W) hi hi1 low kb <;> rfl

/-- The eight honest fields of one window record. -/
theorem rec_fields (f0 f1 : Bool) (rf0 rf1 hi0 hi hi1 low lb : List Bool) (W : Nat)
    (hW : low.length + 2 <= W) (hS : pw 2 low.length < pw 2 W) (hL : binV lb <= pw 2 low.length)
    (h0 : f0 = true -> Exists fun d => hi.length = hi0.length /\ binV hi = binV hi0 + bitN d)
    (h1 : f1 = true -> (Exists fun d => hi1.length = hi.length /\ binV hi1 = binV hi + bitN (!d)) \/ incB hi1 hi = true) :
    Exists fun D0 : List Bool => Exists fun D1 : List Bool => Exists fun k0 : List Bool => Exists fun k1 : List Bool =>
    Exists fun n1 : List Bool => Exists fun n2 : List Bool => Exists fun g : List Bool => Exists fun g3 : List Bool =>
      D0.length = W /\ D1.length = W /\ k0.length = W /\ k1.length = W /\ n1.length = W /\ n2.length = W /\
      g.length = W /\ g3.length = W /\
      skZ0 (f0 :: rf0) D0 hi0 hi low k0 = true /\
      (allF n2 || skZ1 (f1 :: rf1) D1 hi hi1 low k1 || skA (f1 :: rf1) hi hi1 low k1) = true /\
      cntZ low n1 n2 g g3 lb = true := by
  obtain ⟨D0, k0, a1, a2, s0⟩ := Found.Pnp1659.sk0_fields f0 rf0 hi0 hi low W (Nat.le_trans (Nat.le_succ _) hW) h0
  obtain ⟨n1, n2, g, g3, b1, b2, b3, b4, c⟩ := Found.Pnp1658.cnt_fields low lb W hS hL
  obtain ⟨D1, k1, a3, a4, s1⟩ := sk1t_fields f1 rf1 hi hi1 low n2 W hW h1
  exact ⟨D0, D1, k0, k1, n1, n2, g, g3, a1, a3, a2, a4, b1, b2, b3, b4, s0, s1, c⟩

end Found.Pnp1671

#print axioms Found.Pnp1671.skA_fields
#print axioms Found.Pnp1671.sk1t_fields
#print axioms Found.Pnp1671.rec_fields
