/-
  T330 piece 1465. found/Pnp1465 -- reading the cover conclusions (route (a)-2, PNP_MAP note 91
  progress 102, (C1) meaning): with W + rI = itemL W T, entry i of the cover loop (ent of Pnp1454 at
  Q0 + W with stride W + rI) is the block number field fN of item i as the value part reads it. The
  claim part of ItemOK: a claim entry with its flag set names a node that has the value of a J entry or
  of a listed item's block number.

  ent_fN, item_mem, cov1_set.
    * ent_fN, item_mem, cov1_set.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1464

namespace Found.Pnp1465

open Found.Pnp774 (binV)
open Found.Pnp1430 (fN)
open Found.Pnp1438 (itemL)
open Found.Pnp1454 (ent)
open Found.Pnp1456 (memL cov1)

theorem ent_fN (xs : List (List Bool)) (k Q0 W rI T i : Nat) (h : W + rI = itemL W T) :
    ent xs k (Q0 + 1 * W) W rI i = fN xs k (Q0 + 1 * W + i * itemL W T) W 0 := by
  show Found.Pnp1289.rdL xs k (Q0 + 1 * W + i * (W + rI)) W [] = Found.Pnp1289.rdL xs k (Q0 + 1 * W + i * itemL W T + 0 * W) W []
  rw [h, Nat.zero_mul, Nat.add_zero]

/-- Membership among the listed items, read as block number fields. -/
theorem item_mem (xs : List (List Bool)) (k Q0 W rI T n : Nat) (qs u : List Bool) (h : W + rI = itemL W T)
    (hq : binV qs = Q0 + 1 * W) (m : memL xs k (binV qs) W rI n u) :
    Exists fun i => i < n /\ binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) = binV u := by
  obtain ⟨i, hi, e⟩ := m
  refine ⟨i, hi, ?_⟩
  rw [← ent_fN xs k Q0 W rI T i h, ← hq]; exact e

/-- A claim with its flag set: its node is in one of the two lists. -/
theorem cov1_set (u : List Bool) (A B : List Bool -> Prop) (h : cov1 (true :: u) A B) : A u \/ B u := h

end Found.Pnp1465

#print axioms Found.Pnp1465.ent_fN
#print axioms Found.Pnp1465.item_mem
#print axioms Found.Pnp1465.cov1_set
