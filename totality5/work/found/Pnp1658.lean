/-
  T330 piece 1658. found/Pnp1658 -- honest count fields of a window record (route (a)-2, PNP_MAP note
  91 progress 303, completeness step H5b-3a): a window of length L starting at offset lo inside its
  segment of size S (lo < S, L <= S) is cut into the part n1 left in the first segment and the part
  n2 in the next one, with the gaps g (after the window in the first segment, zero when the window
  spills over) and g3 (after n2 in the next segment). cnt_nat gives these four numbers with the four
  equations of the count check; cnt_fields writes them as fields of width W (bitsW, Pnp1385) so that
  the count check cntZ (Pnp1405) of the record accepts (through cntZ_comp, Pnp1426).

  cnt_nat, cnt_fields.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1426
import found.Pnp1385
import found.Pnp1449

namespace Found.Pnp1658

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW binV_bitsW len_bitsW)
open Found.Pnp1405 (cntZ)
open Found.Pnp1449 (le_ex)

/-- The four count numbers of a window. -/
theorem cnt_nat (lo L S : Nat) (hlo : lo < S) (hL : L <= S) :
    Exists fun n1 => Exists fun n2 => Exists fun g => Exists fun g3 =>
      n1 + n2 = L /\ lo + n1 + g = S /\ (n2 = 0 \/ g = 0) /\ n2 + g3 = S /\
      n1 <= S /\ n2 <= S /\ g <= S /\ g3 <= S := by
  cases Nat.lt_or_ge S (lo + L) with
  | inr h =>
    obtain ⟨d, hd⟩ := le_ex h
    refine ⟨L, 0, d, S, Nat.add_zero L, hd.symm, Or.inl rfl, Nat.zero_add S,
      Nat.le_trans (Nat.le_add_left L lo) h, Nat.zero_le S, ?_, Nat.le_refl S⟩
    rw [hd]; exact Nat.le_add_left d (lo + L)
  | inl hlt =>
    obtain ⟨a, ha⟩ := le_ex (Nat.le_of_lt hlo)
    have haL : a <= L := by
      cases Nat.lt_or_ge L a with
      | inl v =>
        have t : lo + L < lo + a := Nat.add_lt_add_left v lo
        rw [<- ha] at t
        exact absurd (Nat.lt_trans t hlt) (Nat.lt_irrefl _)
      | inr v => exact v
    obtain ⟨b, hb⟩ := le_ex haL
    have hbS : b <= S := Nat.le_trans (Nat.le_add_left b a) (by rw [<- hb]; exact hL)
    obtain ⟨c, hc⟩ := le_ex hbS
    refine ⟨a, b, 0, c, hb.symm, (Nat.add_zero _).trans ha.symm, Or.inr rfl, hc.symm, ?_, hbS, Nat.zero_le S, ?_⟩
    · rw [ha]; exact Nat.le_add_left a lo
    · rw [hc]; exact Nat.le_add_left c b

/-- Honest count fields of width W make the count check accept. -/
theorem cnt_fields (low lb : List Bool) (W : Nat) (hS : pw 2 low.length < pw 2 W) (hL : binV lb <= pw 2 low.length) :
    Exists fun n1 : List Bool => Exists fun n2 : List Bool => Exists fun g : List Bool => Exists fun g3 : List Bool =>
      n1.length = W /\ n2.length = W /\ g.length = W /\ g3.length = W /\ cntZ low n1 n2 g g3 lb = true := by
  obtain ⟨a, b, c, d, e1, e2, e3, e4, l1, l2, l3, l4⟩ :=
    cnt_nat (binV low) (binV lb) (pw 2 low.length) (Found.Pnp1373.binV_lt low) hL
  have v : forall x, x <= pw 2 low.length -> binV (bitsW W x) = x := fun x hx =>
    binV_bitsW W x (Nat.lt_of_le_of_lt hx hS)
  refine ⟨bitsW W a, bitsW W b, bitsW W c, bitsW W d, len_bitsW W a, len_bitsW W b, len_bitsW W c, len_bitsW W d, ?_⟩
  apply Found.Pnp1426.cntZ_comp
  · rw [v a l1, v b l2]; exact e1
  · rw [v a l1, v c l3]; exact e2
  · rw [v b l2, v c l3]; exact e3
  · rw [v b l2, v d l4]; exact e4

end Found.Pnp1658

#print axioms Found.Pnp1658.cnt_nat
#print axioms Found.Pnp1658.cnt_fields
