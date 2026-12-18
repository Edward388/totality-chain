/-
  T330 piece 1738. found/Pnp1738 -- the rebuilt window depends on the skeleton only up to the block
  (route (a)-2, PNP_MAP note 91 progress 387, completeness step H6z-3b-2): the cell read rdC (Pnp743) of
  block w reads the skeleton at w (the window base), at the blocks below w (the last toucher, lastH_loc
  of Pnp740) and at the last toucher itself, which is below w (lastB_some, Pnp692). So two skeletons
  that agree on every block up to w give the same cell reads (rdC_congr) and the same rebuilt start
  configuration of block w on the pc and every register (win_congr). The checker rebuilds the window
  from the skeleton table of y, which is the true skeleton on every block up to the bad block in the
  strong induction of the contrapositive (PNP_MAP progress 305), so its rebuilt window is the true one.

  rdC_congr, win_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp746
import found.Pnp740
import found.Pnp692

namespace Found.Pnp1738

set_option autoImplicit false

open Found.Pnp20 (Cfg Eqv)
open Found.Pnp740 (nthP touchH)
open Found.Pnp743 (Val rdC)
open Found.Pnp746 (winCfg)

theorem rdC_congr (c : Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat)
    (h : forall u, u <= w -> H u = H' u) : rdC c b H vals w r i = rdC c b H' vals w r i := by
  unfold rdC
  rw [h w (Nat.le_refl w)]
  rw [Found.Pnp740.lastH_loc b H H' r _ w (fun m hm => h m (Nat.le_of_lt hm))]
  cases e : Found.Pnp692.lastB (touchH b H' r _) w with
  | none => rfl
  | some w' =>
    have lt := (Found.Pnp692.lastB_some _ w w' e).1
    show Found.Pnp731.nthC (Found.Pnp743.nthLL (Found.Pnp741.nthA Found.Pnp743.v0 vals (r + r +
        (match Nat.beq (Found.Pnp707.segI b i) (Found.Pnp707.segI b (nthP (H' w) r).1) with | true => 0 | false => 1) + 1)).2 r)
        (i - Found.Pnp707.segI b (nthP (H w') r).1 * b) =
      Found.Pnp731.nthC (Found.Pnp743.nthLL (Found.Pnp741.nthA Found.Pnp743.v0 vals (r + r +
        (match Nat.beq (Found.Pnp707.segI b i) (Found.Pnp707.segI b (nthP (H' w) r).1) with | true => 0 | false => 1) + 1)).2 r)
        (i - Found.Pnp707.segI b (nthP (H' w') r).1 * b)
    rw [h w' (Nat.le_of_lt lt)]

theorem win_congr (c : Cfg) (b : Nat) (H H' : Nat -> List (Prod Nat Nat)) (vals : List Val) (w : Nat)
    (h : forall u, u <= w -> H u = H' u) : Eqv (winCfg c b H vals w) (winCfg c b H' vals w) := by
  refine ⟨rfl, fun r => ?_⟩
  show Found.Pnp738.mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2 =
    Found.Pnp738.mkL (fun e => rdC c b H' vals w r ((nthP (H' w) r).1 + e)) (nthP (H' w) r).2
  rw [h w (Nat.le_refl w)]
  exact Found.Pnp746.mkL_congr _ _ _ (fun e _ => rdC_congr c b H H' vals w r _ h)

end Found.Pnp1738

#print axioms Found.Pnp1738.rdC_congr
#print axioms Found.Pnp1738.win_congr
