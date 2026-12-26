/-
  T330 piece 3071. found/Pnp3071 -- H67 route (i), MagU piece MU3c-10: the trajectory condition of the round loop from
  an invariant. If Inv z holds of the start state, is kept by one step of the loop, and every state satisfying it lies
  in S and has length at most pe B |z|, then every state along the way does (iter_inv), so the loop of Pnp3069 is one
  program (cf_loopInv). The shape invariant "the state is st X cR Tl Y" is kept by the step (shape_step), so Inv can be
  "shape, plus a bound on the code of the current point".
    * iter_inv, cf_loopInv, shape_step.
  CIC dependence: none.
-/
import found.Pnp3069
namespace Found.Pnp3071
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Pnp3067 (stepR stepR_val)
open Found.Pnp3069 (st cf_loop)

theorem iter_inv (g : List Bool -> List Bool) (I : List Bool -> Prop) (hI : forall s, I s -> I (g s)) :
    forall (i : Nat) (x : List Bool), I x -> I (iterL g i x)
  | 0, _, h => h
  | i + 1, x, h => iter_inv g I hI i (g x) (hI x h)

/-- **the loop is one program under an invariant.** -/
theorem cf_loopInv (R S : List Bool -> Prop) (F x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (cF : CompF S F) (cx : CompF R x0) (cj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR F s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR F) (jl z) (x0 z)) :=
  cf_loop R S F x0 jf jl cF cx cj hjn B
    (fun z hz i _ => hb z hz _ (iter_inv (stepR F) (Inv z) (hs z hz) i (x0 z) (h0 z hz)))

/-- the step keeps the state shape. -/
theorem shape_step (F : List Bool -> List Bool) (X cR Tl Y : List Bool) :
    stepR F (st X cR Tl Y) = st X cR Tl (F (st X cR Tl Y)) :=
  stepR_val F X Y cR Tl

end Found.Pnp3071

#print axioms Found.Pnp3071.iter_inv
#print axioms Found.Pnp3071.cf_loopInv
#print axioms Found.Pnp3071.shape_step
