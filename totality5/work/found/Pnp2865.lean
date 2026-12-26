/-
  T330 piece 2865. found/Pnp2865 -- W53s attack (X3), step X3-4: the count on the filter set is a MOD_3-input count.
  On the filter set of the gate masks (allZ m y (gm gs)) every gate is h3 of its residue mod 3 (Pnp2856.gate_mod3),
  so the gate count equals cntH, the number of gates g with h3 g (r3 (a_g . y)) true (cnt_E); the all-ones input
  lies in the filter set (Pnp2852.allZ_one), so on the filter set the mod 2 cut is the parity cut of cntH (cut2_E):
  the remaining case W53h2 of Pnp2858/2860 is a question about MOD_2 of MOD_3-input gates.
    * cntH, cnt_E, ones_E, cut2_E, cut3_E.
  CIC dependence: none.
-/
import found.Pnp2860
namespace Found.Pnp2865
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2852 (allZ)
open Found.Pnp2854 (gm)
open Found.Pnp2856 (h3 r3)

/-- The count of gates whose mod 3 function is on. -/
def cntH (m : Nat) (y : Nat -> Bool) : List Gate -> Nat
  | [] => 0
  | g :: gs => cond (h3 m g (r3 (lsum g.1 y m))) 1 0 + cntH m y gs

theorem cnt_sub (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (y : Nat -> Bool) (h : allZ m y (gm gs) = true) :
    forall hs : List Gate, (forall g, List.Mem g hs -> List.Mem g gs) -> cnt m y hs = cntH m y hs
  | [], _ => rfl
  | g :: hs, hsub => by
    show cond (gval m g y) 1 0 + cnt m y hs = cond (h3 m g (r3 (lsum g.1 y m))) 1 0 + cntH m y hs
    rw [Found.Pnp2856.gate_mod3 m gs hp y h g (hsub g (.head _)), cnt_sub m gs hp y h hs (fun g' hg => hsub g' (.tail _ hg))]

/-- **On the filter set the gate count is the MOD_3-input count.** -/
theorem cnt_E (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (y : Nat -> Bool) (h : allZ m y (gm gs) = true) : cnt m y gs = cntH m y gs :=
  cnt_sub m gs hp y h gs (fun _ hg => hg)

theorem ones_E (m : Nat) (gs : List Gate) : allZ m (fun _ => true) (gm gs) = true :=
  Found.Pnp2852.allZ_one m (fun _ => true) (fun _ _ => rfl) (gm gs)

theorem cut2_E (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (y : Nat -> Bool) (h : allZ m y (gm gs) = true) :
    Found.Pnp2832.cut2 m gs y = !(Nat.beq (md 2 (cntH m y gs)) (md 2 (cntH m (fun _ => true) gs))) := by
  unfold Found.Pnp2832.cut2
  rw [cnt_E m gs hp y h, cnt_E m gs hp (fun _ => true) (ones_E m gs)]

theorem cut3_E (m : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (y : Nat -> Bool) (h : allZ m y (gm gs) = true) :
    Found.Pnp2832.cut3 m gs y = !(Nat.beq (md 3 (cntH m y gs)) (md 3 (cntH m (fun _ => true) gs))) := by
  unfold Found.Pnp2832.cut3
  rw [cnt_E m gs hp y h, cnt_E m gs hp (fun _ => true) (ones_E m gs)]

end Found.Pnp2865

#print axioms Found.Pnp2865.cnt_sub
#print axioms Found.Pnp2865.cnt_E
#print axioms Found.Pnp2865.ones_E
#print axioms Found.Pnp2865.cut2_E
#print axioms Found.Pnp2865.cut3_E
