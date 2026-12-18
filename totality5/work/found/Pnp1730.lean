/-
  T330 piece 1730. found/Pnp1730 -- the cone list is closed (route (a)-2, PNP_MAP note 91 progress 379,
  completeness step H6x-1): the honest refutation z lists as items the blocks of the cone list
  coneL pr J j of the bad block j (Pnp1281). When j is off J, every listed block is off J and every
  predecessor of a listed block is on J or listed (cone_closed: cone_need gives Need, Need.step gives the
  predecessor Need, need_cone lists it). This is the predecessor and claim closure asked by the honest
  cover pass (no_cwhy_hon, Pnp1728), with pr v the predecessor v - 1 and the claimed nodes of v.

  need_off, cone_closed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1281

namespace Found.Pnp1730

set_option autoImplicit false

open Found.Pnp1280 (Need)
open Found.Pnp1281 (coneL)

theorem need_off (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hj : J j = false) (x : Nat)
    (h : Need pr J j x) : J x = false := by
  cases h with
  | root => exact hj
  | step _ _ _ _ _ hu => exact hu

theorem cone_closed (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (hpr : forall j i, i ∈ pr j -> i < j)
    (hj : J j = false) (x : Nat) (hx : x ∈ coneL pr J j) :
    J x = false /\ forall u, u ∈ pr x -> J u = true \/ u ∈ coneL pr J j := by
  have nx : Need pr J j x := Found.Pnp1281.cone_need pr J j _ [] (fun _ h => nomatch h) x hx
  have ox := need_off pr J j hj x nx
  refine ⟨ox, fun u hu => ?_⟩
  cases e : J u with
  | true => exact Or.inl rfl
  | false => exact Or.inr (Found.Pnp1281.need_cone pr J j hpr u (Need.step x u nx ox hu e))

end Found.Pnp1730

#print axioms Found.Pnp1730.need_off
#print axioms Found.Pnp1730.cone_closed
