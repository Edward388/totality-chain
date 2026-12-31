/-
  T330 piece 3541. found/Pnp3541 -- chain 3, step c5d-14c: the dnS loop is window 4's DNfun2.
  dnS (Pnp3514) runs the depth/size step from the back (state j+1 = step of state j); window 4's DNfun2 (AccFold2)
  recurses from the front over the layer list. One step at the front is the same as one step at the back (dnS_shift),
  so after |T| steps the (D, N) part of dnS is DNfun2 T B D N (dnS_dnfun). This lets the final-value hypotheses of
  vb_ffMsT be read off window 4's bounds on DNfun2.
    * st1, dnS_shift, dnS_dnfun.
  CIC dependence: none.
-/
import found.Pnp3514
import lib.acc.AccFold2
namespace Found.Pnp3541
set_option autoImplicit false
open Found.Pnp3514 (dnS)

/-- one step of the loop on (B, D, N). -/
def st1 (B : List (Nat × Nat)) (D N : Nat) : List (Nat × Nat) × (Nat × Nat) :=
  (LibAccDepthBd.tlB B,
    (Nat.mul D (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 N)) (LibAccDepthBd.hdB B).1),
     Nat.mul N (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 N) (LibAccDepthBd.hdB B).2) D)))

theorem dnS_shift (B : List (Nat × Nat)) (D N : Nat) : forall j,
    dnS B D N (j + 1) = dnS (st1 B D N).1 (st1 B D N).2.1 (st1 B D N).2.2 j
  | 0 => rfl
  | j + 1 => by
    show (LibAccDepthBd.tlB (dnS B D N (j + 1)).1,
      (Nat.mul (dnS B D N (j + 1)).2.1 (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (dnS B D N (j + 1)).2.2))
        (LibAccDepthBd.hdB (dnS B D N (j + 1)).1).1),
       Nat.mul (dnS B D N (j + 1)).2.2 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (dnS B D N (j + 1)).2.2)
        (LibAccDepthBd.hdB (dnS B D N (j + 1)).1).2) (dnS B D N (j + 1)).2.1))) = _
    rw [dnS_shift B D N j]
    rfl

/-- **after |T| steps the (D, N) part of dnS is window 4's DNfun2.** -/
theorem dnS_dnfun : forall (T : List LibAccDepthSeed.Lay) (B : List (Nat × Nat)) (D N : Nat),
    (dnS B D N T.length).2 = LibAccFold2.DNfun2 T B D N
  | [], _, _, _ => rfl
  | _ :: T, B, D, N => by
    show (dnS B D N (T.length + 1)).2 = LibAccFold2.DNfun2 T (st1 B D N).1 (st1 B D N).2.1 (st1 B D N).2.2
    rw [dnS_shift B D N T.length]
    exact dnS_dnfun T _ _ _

end Found.Pnp3541

#print axioms Found.Pnp3541.dnS_shift
#print axioms Found.Pnp3541.dnS_dnfun
