/-
  T330 piece 2716. found/Pnp2716 -- H67 path (i), piece K6f-15e1: the round's choice is the least threshold count.
  The rounds of Pnp2685 pick amin (ctrH ps) over the candidates, ctrH ps y = pow2 (cntB (m < M gated value) M) * pow2 c.
  The gate cond (ble (m + 1) M) is true below M, so the count is cntB (hv ps y) M with hv ps y m the threshold value
  of seed m (ctrH_eq), and by Pnp2710.amin_scale the choice is the candidate with the least such count (round_cnt):
  amin (ctrH ps) y0 pts = amin (cntV ps) y0 pts. This is the value the round circuit (Pnp2714 counts, Pnp2709
  selection) computes.
    * hv, cntV, ctrH_eq, round_cnt.
  CIC dependence: none.
-/
import found.Pnp2715
import found.Pnp2714
import found.Pnp2685
namespace Found.Pnp2716
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp2591 (wcnt)
open Found.Pnp2646 (cntB)
open Found.Pnp2636 (amin)
open Found.Pnp2685 (ctrH)

/-- The threshold value of seed m for candidate y after points ps. -/
def hv (n L l hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool)
    (m : Nat) : Bool :=
  Nat.ble hh (wcnt (Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) (g m))

/-- The candidate's count: how many seeds meet the threshold. -/
def cntV (n L l M hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool)) (y : List Bool) : Nat :=
  cntB (hv n L l hh f g ps y) M

theorem ctrH_eq (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (y : List Bool) : ctrH n L l M c hh f g ps y = pow2 (cntV n L l M hh f g ps y) * pow2 c := by
  unfold ctrH cntV
  rw [Found.Pnp2685.cntB_congr _ (hv n L l hh f g ps y) M (fun m hm => by
    rw [show Nat.ble (m + 1) M = true from Nat.ble_eq_true_of_le hm]; rfl)]

/-- **The round picks the least count.** -/
theorem round_cnt (n L l M c hh : Nat) (f : List Bool -> Bool) (g : Nat -> List (List Bool)) (ps : List (List Bool))
    (y0 : List Bool) (pts : List (List Bool)) :
    amin (ctrH n L l M c hh f g ps) y0 pts = amin (cntV n L l M hh f g ps) y0 pts := by
  rw [Found.Pnp2685.amin_congr _ (fun y => pow2 (cntV n L l M hh f g ps y) * pow2 c) y0 pts
    (fun y _ => ctrH_eq n L l M c hh f g ps y)]
  exact Found.Pnp2710.amin_scale _ (pow2 c) (Found.Pnp2710.pow2_pos2 c) y0 pts

end Found.Pnp2716

#print axioms Found.Pnp2716.ctrH_eq
#print axioms Found.Pnp2716.round_cnt
