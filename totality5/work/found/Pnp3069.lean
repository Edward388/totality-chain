/-
  T330 piece 3069. found/Pnp3069 -- H67 route (i), MagU piece MU3c-9: the round loop as one program.
  With st Y = enc (enc X (enc Y cR)) Tl, j steps of stepR F (Pnp3067) from st Y give st (yIt j Y), where yIt runs the
  rounds: yIt (j+1) Y = yIt j (F (st Y)) (iter_shape); so the point after j rounds is ptOf of the j-th state
  (loop_pt). By cf_iterG (Owf229), if F is a program on the states S met along the way and those states have length
  at most a polynomial, the whole loop of jl z rounds is one program (cf_loop).
    * st, yIt, iter_shape, loop_pt, cf_loop.
  CIC dependence: none.
-/
import found.Pnp3067
import found.Owf229
namespace Found.Pnp3069
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Owf229 (cf_iterG)
open Found.Pnp3067 (ptOf stepR ptOf_val stepR_val cf_stepR)

/-- the state with current point Y. -/
def st (X cR Tl Y : List Bool) : List Bool := enc (enc X (enc Y cR)) Tl

/-- the current point after j rounds. -/
def yIt (F : List Bool -> List Bool) (X cR Tl : List Bool) : Nat -> List Bool -> List Bool
  | 0, Y => Y
  | j + 1, Y => yIt F X cR Tl j (F (st X cR Tl Y))

theorem iter_shape (F : List Bool -> List Bool) (X cR Tl : List Bool) : forall (j : Nat) (Y : List Bool),
    iterL (stepR F) j (st X cR Tl Y) = st X cR Tl (yIt F X cR Tl j Y)
  | 0, _ => rfl
  | j + 1, Y => by
    show iterL (stepR F) j (stepR F (st X cR Tl Y)) = _
    rw [show stepR F (st X cR Tl Y) = st X cR Tl (F (st X cR Tl Y)) from stepR_val F X Y cR Tl]
    exact iter_shape F X cR Tl j (F (st X cR Tl Y))

/-- **the point after j rounds.** -/
theorem loop_pt (F : List Bool -> List Bool) (X cR Tl Y : List Bool) (j : Nat) :
    ptOf (iterL (stepR F) j (st X cR Tl Y)) = yIt F X cR Tl j Y := by
  rw [iter_shape F X cR Tl j Y]
  exact ptOf_val X _ cR Tl

/-- **the round loop is one program.** -/
theorem cf_loop (R S : List Bool -> Prop) (F x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat)
    (cF : CompF S F) (cx : CompF R x0) (cj : CompF R jf) (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE)
    (htraj : forall z, R z -> forall i, i < jl z ->
      S (iterL (stepR F) i (x0 z)) /\ (iterL (stepR F) i (x0 z)).length <= pe B z.length) :
    CompF R (fun z => iterL (stepR F) (jl z) (x0 z)) :=
  cf_iterG R S (stepR F) x0 jf jl (cf_stepR S F cF) cx cj hjn B htraj

end Found.Pnp3069

#print axioms Found.Pnp3069.iter_shape
#print axioms Found.Pnp3069.loop_pt
#print axioms Found.Pnp3069.cf_loop
