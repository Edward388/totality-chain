/-
  T330 piece 1676. found/Pnp1676 -- the honest record field list of one item (route (a)-2, PNP_MAP
  note 91 progress 325, completeness step H6h): given, for every record i < T, the claim cells
  f0 i :: rf0 i and f1 i :: rf1 i, the high chunks hi0 i, hi i, hi1 i, the low part low i and the
  length lb i of the window, with the conditions of rec_fields (Pnp1671), there is one list recs of
  8 T fields of width W such that the three checks of every record accept on its fields at
  8 i + 0, ..., 8 i + 7 in the order k0, n1, k1, n2, D0, D1, g, g3 (recs_all). This is rec_list
  (Pnp1674) applied to rec_fields; the values do not depend on recs, so the honest z can be written
  from recs afterwards.

  RecOk, recOk_congr, recs_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1671
import found.Pnp1674

namespace Found.Pnp1676

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1653 (nthL AllW)
open Found.Pnp1354 (allF)
open Found.Pnp1371 (incB)
open Found.Pnp1372 (bitN)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)
open Found.Pnp1665 (skA)

/-- The three checks of one record on the fields fl 0, ..., fl 7. -/
def RecOk (F0 F1 hi0 hi hi1 low lb : List Bool) (fl : Nat -> List Bool) : Prop :=
  skZ0 F0 (fl 4) hi0 hi low (fl 0) = true /\
  (allF (fl 3) || skZ1 F1 (fl 5) hi hi1 low (fl 2) || skA F1 hi hi1 low (fl 2)) = true /\
  cntZ low (fl 1) (fl 3) (fl 6) (fl 7) lb = true

theorem recOk_congr (F0 F1 hi0 hi hi1 low lb : List Bool) (fl gl : Nat -> List Bool)
    (h : forall j, j < 8 -> fl j = gl j) (r : RecOk F0 F1 hi0 hi hi1 low lb gl) : RecOk F0 F1 hi0 hi hi1 low lb fl := by
  obtain ⟨a, b, c⟩ := r
  have lt : forall j, Nat.ble (j + 1) 8 = true -> j < 8 := fun j e => Nat.le_of_ble_eq_true e
  refine ⟨?_, ?_, ?_⟩
  · rw [h 4 (lt 4 rfl), h 0 (lt 0 rfl)]; exact a
  · rw [h 3 (lt 3 rfl), h 5 (lt 5 rfl), h 2 (lt 2 rfl)]; exact b
  · rw [h 1 (lt 1 rfl), h 3 (lt 3 rfl), h 6 (lt 6 rfl), h 7 (lt 7 rfl)]; exact c

/-- The honest record field list of one item. -/
theorem recs_all (W T : Nat) (f0 f1 : Nat -> Bool) (rf0 rf1 hi0 hi hi1 low lb : Nat -> List Bool)
    (hW : forall i, i < T -> (low i).length + 2 <= W)
    (hS : forall i, i < T -> pw 2 (low i).length < pw 2 W)
    (hL : forall i, i < T -> binV (lb i) <= pw 2 (low i).length)
    (h0 : forall i, i < T -> f0 i = true -> Exists fun d => (hi i).length = (hi0 i).length /\ binV (hi i) = binV (hi0 i) + bitN d)
    (h1 : forall i, i < T -> f1 i = true -> (Exists fun d => (hi1 i).length = (hi i).length /\
      binV (hi1 i) = binV (hi i) + bitN (!d)) \/ incB (hi1 i) (hi i) = true) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ AllW W recs /\
      forall i, i < T -> RecOk (f0 i :: rf0 i) (f1 i :: rf1 i) (hi0 i) (hi i) (hi1 i) (low i) (lb i)
        (fun j => nthL recs (8 * i + j)) := by
  have E := Found.Pnp1674.rec_list W
    (fun i L => RecOk (f0 i :: rf0 i) (f1 i :: rf1 i) (hi0 i) (hi i) (hi1 i) (low i) (lb i) (fun j => nthL L j)) T
    (fun i hi' => by
      obtain ⟨D0, D1, k0, k1, n1, n2, g, g3, a1, a2, a3, a4, a5, a6, a7, a8, s0, s1, c⟩ :=
        Found.Pnp1671.rec_fields (f0 i) (f1 i) (rf0 i) (rf1 i) (hi0 i) (hi i) (hi1 i) (low i) (lb i) W
          (hW i hi') (hS i hi') (hL i hi') (h0 i hi') (h1 i hi')
      exact ⟨[k0, n1, k1, n2, D0, D1, g, g3], rfl, ⟨a3, a5, a4, a6, a1, a2, a7, a8, trivial⟩, s0, s1, c⟩)
  obtain ⟨recs, hl, hw, hr⟩ := E
  refine ⟨recs, hl, hw, fun i hi' => ?_⟩
  obtain ⟨L, _, r, e⟩ := hr i hi'
  exact recOk_congr _ _ _ _ _ _ _ _ _ e r

end Found.Pnp1676

#print axioms Found.Pnp1676.recOk_congr
#print axioms Found.Pnp1676.recs_all
