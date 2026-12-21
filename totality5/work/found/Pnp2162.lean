/-
  T330 piece 2162. found/Pnp2162 -- the front hypothesis from the front layout (route (a)-2, concrete
  checker H10 step (v), part (E6) F6c). On the tape list setS (setS xs1 k z) k2 z2 the test name z2 sits at
  position 0 of string k2 when k2 < xs1.length (len_setS, strAt_setS_eq of Pnp1898). hfr_of_front: a front
  layout (FrontAt, Pnp2161) and Wps of constant length give the front hypothesis hFr of sound_accF6
  (Pnp2160) for every z and z2.

  len_setS, pos_slot, hfr_of_front.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2161

namespace Found.Pnp2162

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV irun)
open Found.Pnp799 (IRuns)
open Found.Pnp1430 (fN)
open Found.Pnp2108 (chkT)
open Found.Pnp2114 (Pos)
open Found.Pnp2118 (dZ3)
open Found.Pnp2161 (FrontAt front_all)

theorem len_setS : forall (xs : List (List Bool)) (k : Nat) (v : List Bool), (Found.Pnp1865.setS xs k v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, v => congrArg (fun n => n + 1) (len_setS xs k v)

theorem pos_slot (xs1 : List (List Bool)) (k k2 : Nat) (hk : k2 < xs1.length) (z z2 : List Bool) :
    Pos (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k2 0 z2 := fun i => by
  show Found.Pnp774.strAt (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k2 (0 + i) = Found.Pnp774.bitAt z2 i
  rw [Nat.zero_add]
  have h' : k2 < (Found.Pnp1865.setS xs1 k z).length := by rw [len_setS]; exact hk
  exact Found.Pnp1898.strAt_setS_eq (Found.Pnp1865.setS xs1 k z) k2 z2 h' i

theorem hfr_of_front (xs1 : List (List Bool)) (q : List IIns) (oF k k2 oH Er K s h N L : Nat) (psK Ps Wps : Nat -> List Bool)
    (ps pj : List Bool) (he : FrontAt q oF k k2 oH Er K s (2 * (h + 1)) N psK Ps Wps ps pj)
    (hwW : forall d, (Wps d).length = L) (hk : k2 < xs1.length) :
    forall z z2 : List Bool, ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (dZ3 (N + 3) z2)) = true -> Exists fun n => IRuns (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n oF (fun _ => []) oH (fun _ => [])) /\ ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (dZ3 (N + 3) z2)) = false -> Exists fun n => Exists fun y : Nat -> List Bool => irun (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n (Cfg.mk oF (fun _ => [])) = Cfg.mk Er y) :=
  fun z z2 => front_all (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q oF k k2 oH Er K s (2 * (h + 1)) N psK Ps Wps ps pj he L
    (fun r e => Nat.le_of_eq (hwW (2 * r + e))) z2 (pos_slot xs1 k k2 hk z z2)

end Found.Pnp2162

#print axioms Found.Pnp2162.len_setS
#print axioms Found.Pnp2162.pos_slot
#print axioms Found.Pnp2162.hfr_of_front
