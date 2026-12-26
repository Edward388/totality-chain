/-
  T330 piece 2760. found/Pnp2760 -- H67 path (i), piece K6f-21d2: the search output meets the fill condition.
  Let Q w say that the string w codes a good circuit (goodB n L (toV L w)) that is right on the rounds ps. If P is a
  prefix oracle for Q (as in Pnp2759) then V0 = toV L (srch P L []) satisfies the hypothesis of Pnp2758.good_setW1:
  either V0 is in filt (rightAll f ps) (RW n L L), or that list is empty (srch_V0). When P [] = true the search finds
  a solution (Pnp2759.srch_ok) and its code lies in RW n L L; when P [] = false no witness string exists, so no circuit
  in RW n L L is right on ps.
    * QW, srch_V0.
  CIC dependence: none.
-/
import found.Pnp2759
import found.Pnp2668
import found.Pnp2673
import found.Pnp2643
namespace Found.Pnp2760
set_option autoImplicit false
open Found.Pnp2512 (NG)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2665 (RW toV goodB)
open Found.Pnp2759 (Ext srch)

/-- The string w codes a good circuit right on ps. -/
def QW (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (w : List Bool) : Prop :=
  goodB n L (toV L w) = true /\ rightAll f ps (toV L w) = true

/-- **The search output is the remaining witness, or there is none.** -/
theorem srch_V0 (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (P : List Bool -> Bool)
    (hP : forall u, u.length ≤ L -> P u = true -> Ext L (QW n L f ps) u)
    (hP' : forall u, u.length ≤ L -> Ext L (QW n L f ps) u -> P u = true) :
    List.Mem (toV L (srch P L [])) (filt (rightAll f ps) (RW n L L)) \/ filt (rightAll f ps) (RW n L L) = [] := by
  cases e : P [] with
  | true =>
    left
    have hq := Found.Pnp2759.srch_ok L (QW n L f ps) P hP hP' L [] (Nat.zero_add L) e
    have hl : (srch P L []).length = L := (Found.Pnp2759.srch_len P L []).trans (Nat.zero_add L)
    apply Found.Pnp2607.filt_mem _ _ _ _ hq.2
    show List.Mem (toV L (srch P L [])) ((filt (fun w => goodB n L (toV L w)) (Found.Pnp8.allBits L)).map (toV L))
    exact Found.Pnp2668.mem_map_of (toV L) _ _ (Found.Pnp2607.filt_mem _ _ _ (Found.Pnp2668.mem_allBits L _ hl) hq.1)
  | false =>
    right
    cases hf : filt (rightAll f ps) (RW n L L) with
    | nil => rfl
    | cons V rest =>
      have hV : List.Mem V (filt (rightAll f ps) (RW n L L)) := by rw [hf]; exact .head _
      obtain ⟨hR, hr⟩ := Found.Pnp2607.mem_filt _ _ _ hV
      obtain ⟨w, hw, hwV⟩ := Found.Pnp2643.mem_map_inv (toV L) V _ hR
      obtain ⟨hwa, hg⟩ := Found.Pnp2607.mem_filt _ _ _ hw
      have hwl : w.length = L := Found.Pnp8.allBits_len L w (Found.Pnp2673.mem_InL w _ hwa)
      have hx : P [] = true := hP' [] (Nat.zero_le L) ⟨w, hwl, hg, by show rightAll f ps (toV L w) = true; rw [hwV]; exact hr⟩
      rw [e] at hx
      cases hx

end Found.Pnp2760

#print axioms Found.Pnp2760.srch_V0
