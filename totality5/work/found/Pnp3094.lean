/-
  T330 piece 3094. found/Pnp3094 -- H67 route (i), MagU piece MU3c-22a: the starting state of the round loop.
  x0S builds the round input from the seed-list code X z, the starting point code Y z, the context cR z and the
  candidate-list code Z z. It is one program when its four parts are (cf_x0S). When X and Z are the cList codes of
  xsF z and ysF z and Y is the code of a starting point y0 z in the bound, the starting state satisfies the invariant
  InvL (h0_x0S), which is the hypothesis h0 of cf_loopP (Pnp3093).
    * x0S, cf_x0S, h0_x0S.
  CIC dependence: none.
-/
import found.Pnp3093
namespace Found.Pnp3094
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf219 (CompF)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3080 (InvL)

variable {T : Ty}

/-- the starting state from its four parts. -/
def x0S (X Y cR Z : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (enc (X z) (enc (Y z) (cR z))) (enc (Z z) [])

/-- **the starting state is one program.** -/
theorem cf_x0S (R : List Bool -> Prop) (X Y cR Z : List Bool -> List Bool)
    (cX : CompF R X) (cY : CompF R Y) (cC : CompF R cR) (cZ : CompF R Z) : CompF R (x0S X Y cR Z) :=
  cf_cons2 R _ _ (cf_cons2 R _ _ cX (cf_cons2 R _ _ cY cC)) (cf_cons2 R _ _ cZ (cf_const R []))

/-- **the starting state satisfies the invariant.** -/
theorem h0_x0S (Bd : List Bool -> Ty.D (CT T) -> Prop) (xsF ysF : List Bool -> List (List Bool))
    (cR : List Bool -> List Bool) (y0 : List Bool -> Ty.D (CT T)) (z : List Bool) (hb : Bd z (y0 z)) :
    InvL (Bd z) (xsF z) (ysF z) (cR z)
      (x0S (fun z => cList (fun x => x) (xsF z)) (fun z => cV (vc (CT T) (y0 z))) cR (fun z => cList (fun x => x) (ysF z)) z) :=
  Exists.intro (y0 z) (And.intro rfl hb)

end Found.Pnp3094

#print axioms Found.Pnp3094.cf_x0S
#print axioms Found.Pnp3094.h0_x0S
