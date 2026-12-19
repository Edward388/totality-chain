/-
  T330 piece 1903. found/Pnp1903 -- a window read depends on the skeleton only up to its node (route
  (a)-2, PNP_MAP note 91 progress 570, completeness step H9d1e25-9w): the last-contact search lastB
  over the nodes below w depends only on the predicate below w (lastB_congrB), the contact test touchH
  at node m reads only the skeleton at m (touch_congr), and the window read rdC (Pnp743) at node w
  reads the skeleton at w, the contacts below w and, when a last contact w' < w is found, the skeleton
  at w' (lastB_some, Pnp692). So two skeletons equal at every node u <= w give the same window read
  (rdC_congr). This is step (a) of the CfgEq route for the congruence of F2 in the skeleton (PNP_MAP
  progress 569).

  lastB_congrB, touch_congr, rdC_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp743

namespace Found.Pnp1903

set_option autoImplicit false

open Found.Pnp692 (lastB)
open Found.Pnp740 (touchH)
open Found.Pnp743 (rdC)

theorem lastB_congrB (f g : Nat -> Bool) : forall w, (forall m, m < w -> f m = g m) -> lastB f w = lastB g w
  | 0, _ => rfl
  | w + 1, h => by
    show (match f w with | true => some w | false => lastB f w) = (match g w with | true => some w | false => lastB g w)
    rw [h w (Nat.lt_succ_self w), lastB_congrB f g w (fun m hm => h m (Nat.lt_succ_of_lt hm))]

theorem touch_congr (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (r s m : Nat) (h : H m = H' m) :
    touchH b H r s m = touchH b H' r s m := by
  unfold touchH
  rw [h]

theorem rdC_congr (c : Found.Pnp20.Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Found.Pnp743.Val)
    (w r i : Nat) (hH : forall u, u <= w -> H u = H' u) :
    rdC c b H vals w r i = rdC c b H' vals w r i := by
  unfold rdC
  rw [hH w (Nat.le_refl w)]
  rw [lastB_congrB (touchH b H r _) (touchH b H' r _) w
    (fun m hm => touch_congr b H H' r _ m (hH m (Nat.le_of_lt hm)))]
  cases hl : lastB (touchH b H' r _) w with
  | none => rfl
  | some w' =>
    have e := hH w' (Nat.le_of_lt (Found.Pnp692.lastB_some _ w w' hl).1)
    exact congrArg (fun t => Found.Pnp731.nthC
        (Found.Pnp743.nthLL (Found.Pnp741.nthA Found.Pnp743.v0 vals ((r + r +
          (match (Found.Pnp707.segI b i).beq (Found.Pnp707.segI b (Found.Pnp740.nthP (H' w) r).fst) with
            | true => 0
            | false => 1)) + 1)).snd r)
        (i - Found.Pnp707.segI b (Found.Pnp740.nthP t r).fst * b)) e

end Found.Pnp1903

#print axioms Found.Pnp1903.lastB_congrB
#print axioms Found.Pnp1903.touch_congr
#print axioms Found.Pnp1903.rdC_congr
