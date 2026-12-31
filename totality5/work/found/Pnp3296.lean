/-
  T330 piece 3296. found/Pnp3296 -- H67 route (i), MagU piece U3c-5d-1: the chosen points meet the round-input
  conditions. LenT k and InT T are "every point" conditions (lenT_of, inT_of of Pnp3158). The round choice picks a candidate
  (iterP_amin of Pnp2667), so when every candidate has pow2 |y| = |T| and val y < |T| (and so has the default), every
  chosen point does too (pts_ok). After t + 1 rounds the chosen list is not empty, so it is ps ++ [y] for some ps, y
  (iterP_last).
    * pts_ok, iterP_snoc, iterP_last.
  CIC dependence: none.
-/
import found.Pnp3129
import found.Pnp2667
import found.Pnp3158
namespace Found.Pnp3296
set_option autoImplicit false
open Found.Pnp9 (pow2)
open Found.Pnp3129 (LenT)
open Found.Pnp3127 (InT)
open Found.Pnp2638 (iterP)
open Found.Pnp2636 (amin)

/-- **every chosen point has the table's padded length and indexes inside the table.** -/
theorem pts_ok (T : List Bool) (A : List (List Bool) -> List Bool -> Nat) (d : List Bool)
    (hd : pow2 d.length = T.length /\ Found.Owf295.val d < T.length) (pts : List (List Bool))
    (hp : forall y, List.Mem y pts -> pow2 y.length = T.length /\ Found.Owf295.val y < T.length) (t : Nat) :
    LenT T.length (iterP (fun ps => amin (A ps) d pts) t []) /\ InT T (iterP (fun ps => amin (A ps) d pts) t []) := by
  have h := Found.Pnp2667.iterP_amin (fun y : List Bool => pow2 y.length = T.length /\ Found.Owf295.val y < T.length)
    A d hd pts hp t [] (fun _ hy => nomatch hy)
  exact ⟨Found.Pnp3158.lenT_of _ _ (fun q hq => (h q hq).1), Found.Pnp3158.inT_of _ _ (fun q hq => (h q hq).2)⟩

theorem iterP_snoc {X : Type} (step : List X -> X) : forall (t : Nat) (ps : List X),
    Exists fun qs : List X => Exists fun y : X => iterP step (t + 1) ps = qs ++ [y]
  | 0, ps => ⟨ps, step ps, rfl⟩
  | t + 1, ps => iterP_snoc step t (ps ++ [step ps])

/-- **after at least one round the chosen list ends in a last point.** -/
theorem iterP_last {X : Type} (step : List X -> X) (t : Nat) :
    Exists fun qs : List X => Exists fun y : X => iterP step (t + 1) [] = qs ++ [y] := iterP_snoc step t []

end Found.Pnp3296

#print axioms Found.Pnp3296.pts_ok
#print axioms Found.Pnp3296.iterP_snoc
#print axioms Found.Pnp3296.iterP_last
