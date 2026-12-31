/-
  T330 piece 3191. found/Pnp3191 -- H67 route (i), MagU piece MU3c-28b-6r10: LoopSh on invariant states. If the loop
  invariant InvP Bd X cR Tl s (Pnp3075) is taken with the seed list X = cList (seedL tr M), the seed table context cR,
  the candidate tail Tl = enc (cList ys) [] and a bound Bd that keeps the points of the current value of the padded
  length, then the state satisfies LoopSh and the shape equation of cf_loopG1 (loopSh_inv; the point list is
  revL y.2, Pnp3109.revL_revL).
    * loopSh_inv.
  CIC dependence: none.
-/
import found.Pnp3187
namespace Found.Pnp3191
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3108 (revL)
open Found.Pnp3109 (revL_revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3185 (LoopSh)
open Found.Pnp3187 (loopSh_st hz_st)

/-- **invariant loop states have the shape LoopSh.** -/
theorem loopSh_inv (M : Nat) (T : List Bool) (n L l hh : Nat) (gs : List (List Bool)) (rest : List Bool)
    (ys : List (List Bool)) (hMg : M <= gs.length) (hg0 : 0 < gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hys : forall y, y ∈ ys -> y.length = 0 \/ pow2 y.length = T.length)
    (Bd : Ty.D (CT (.list (.list .bool))) -> Prop)
    (hBd : forall y, Bd y -> forall q, List.Mem q (revL y.2) -> pow2 q.length = T.length) (s : List Bool)
    (hs : InvP Bd (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
      (enc (cList (fun x => x) ys) []) s) :
    LoopSh M (c0S s) (xsS s) (ysS s) /\
      s = enc (enc (cList (fun x => x) (xsS s)) (c0S s)) (enc (cList (fun x => x) (ysS s)) []) := by
  have ⟨y, e, hb⟩ := hs
  subst e
  exact ⟨loopSh_st M y (revL y.2) T n L l hh gs rest ys (revL_revL y.2).symm hMg hg0 hsel (hBd y hb) hys,
    hz_st (seedL tr M) ys _ _⟩

end Found.Pnp3191

#print axioms Found.Pnp3191.loopSh_inv
