/-
  T330 piece 1555. found/Pnp1555 -- the goal block check with the skeleton entry check appended
  (route (a)-2, PNP_MAP note 91 progress 188, check (C2)): any check that either rejects or ends at
  o with the window block WReady R W s jv (as the strict item run item_runS of Pnp1532 does, with
  its other facts Pr on the end state) followed by the K register checks SkAllAt (Pnp1543) on the
  base R + 24 either rejects or ends at o + D K with the end state of the item check still
  described (Pr on it), the entry equations SkEq of every register r < K at the node jv, the window
  block back, and every register outside the block as at the end of the item check (c2_tail, with
  sk_win of Pnp1547).

  c2_tail.
    * c2_tail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1547

namespace Found.Pnp1555

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp1432 (WReady)
open Found.Pnp1543 (SkAllAt SkEq)

/-- A check ending with the window block, then the skeleton entry check. -/
theorem c2_tail (xs : List (List Bool)) (q : List IIns) (o0 o D k R Nn K s W : Nat)
    (ps0 ps1 ps2 ps3 : Nat -> List Bool) (jv : List Bool) (he : SkAllAt q o D k (R + 24) Nn K ps0 ps1 ps2 ps3)
    (x0 : Nat -> List Bool) (Pr : (Nat -> List Bool) -> Prop)
    (h0 : Exists fun N => Exists fun y =>
      (IRuns xs q N o0 x0 o y /\ Pr y /\ WReady R W s jv y) \/ IRuns xs q N o0 x0 Nn y) :
    Exists fun N => Exists fun z =>
      (Exists fun y => Pr y /\ IRuns xs q N o0 x0 (o + D * K) z /\
        (forall r, r < K -> SkEq xs k s W (ps0 r) (ps1 r) (ps2 r) (ps3 r) jv) /\
        WReady R W s jv z /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> z i = y i) \/
      IRuns xs q N o0 x0 Nn z := by
  obtain ⟨N0, y, h⟩ := h0
  cases h with
  | inr r => exact ⟨N0, y, Or.inr r⟩
  | inl a =>
    obtain ⟨N, z, t⟩ := Found.Pnp1547.sk_win xs q o0 N0 o D k R Nn K s W ps0 ps1 ps2 ps3 jv he x0 y a.1 a.2.2
    refine ⟨N, z, ?_⟩
    cases t with
    | inl b => exact Or.inl ⟨y, a.2.1, b⟩
    | inr b => exact Or.inr b

end Found.Pnp1555

#print axioms Found.Pnp1555.c2_tail
