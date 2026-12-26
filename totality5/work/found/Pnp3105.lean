/-
  T330 piece 3105. found/Pnp3105 -- H67 route (i), MagU piece MU3c-25e: the value of the loop with context-aware points.
  Fr2 is the round step of the loop of Pnp3104 with the decoders c0S, xsS, ysS of Pnp3078, and outR2 the round's value
  from the point y with the context-aware candidate list usOf2 of Pnp3102. On an invariant state one round gives the
  code of outR2 (F_at2), so j rounds give the code of itR outR2 j y (loop_val2) and the decoded point is
  itR outR2 j y (loop_dec2). outR2 is outR of Pnp3081 with the point function pt (enc c0 .) for the context c0 of y
  (outR2_eq), so the one-round facts of Pnp3098 and Pnp3100 apply to it, and with it_iterP of Pnp3099 the loop
  computes the rounds once one round is matched (loop_iterP2).
    * Fr2, outR2, F_at2, loop_val2, loop_dec2, outR2_eq, loop_iterP2.
  CIC dependence: none.
-/
import found.Pnp3104
import found.Pnp3099
namespace Found.Pnp3105
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR ptOf ptOf_val)
open Found.Pnp3069 (st)
open Found.Pnp3071 (shape_step)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS xsS_val c0S_val ysS_val)
open Found.Pnp3081 (outR yaS_at)
open Found.Pnp3097 (itR)
open Found.Pnp3099 (it_iterP itR_rec)
open Found.Pnp3102 (usOf2)

variable {T : Ty}

/-- the round step of the loop with context-aware points. -/
def Fr2 (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (s : List Bool) : List Bool :=
  cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0S s) (xsS s) (ysS s)) Env.nil))))

/-- the round's value from the point y, with context-aware points. -/
def outR2 (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) : Ty.D (CT T) :=
  den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons y (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (enc (cV (vc (CT T) y)) cR) xs ys) Env.nil))

/-- **one round on an invariant state.** -/
theorem F_at2 (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) :
    Fr2 qf pt (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) =
      cV (vc (CT T) (outR2 qf pt xs ys cR y)) := by
  show cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons (yaS T (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))))
      (Env.cons (t := .list (.prod (.list .bool) T))
        (usOf2 qf pt (c0S (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))
          (xsS (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))
          (ysS (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))) Env.nil)))) = _
  rw [yaS_at, c0S_val, xsS_val, ysS_val]
  rfl

theorem loop_val2 (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool) :
    forall (j : Nat) (y : Ty.D (CT T)),
    iterL (stepR (Fr2 qf pt)) j (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) =
      st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) (itR (outR2 qf pt xs ys cR) j y)))
  | 0, _ => rfl
  | j + 1, y => by
    show iterL (stepR (Fr2 qf pt)) j (stepR (Fr2 qf pt)
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y)))) = _
    rw [shape_step, F_at2]
    exact loop_val2 qf pt xs ys cR j (outR2 qf pt xs ys cR y)

theorem loop_dec2 (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (j : Nat) (y : Ty.D (CT T)) :
    decC (CT T) (ptOf (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))))) = itR (outR2 qf pt xs ys cR) j y := by
  rw [loop_val2]
  exact (congrArg (decC (CT T)) (ptOf_val (cList (fun x => x) xs) _ cR (enc (cList (fun x => x) ys) []))).trans (decC_ok (CT T) _)

/-- **outR2 is outR with the point function seen through the context of y.** -/
theorem outR2_eq (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) :
    outR2 qf pt xs ys cR y = outR qf (fun y' => pt (enc (enc (cV (vc (CT T) y)) cR) y')) xs ys cR y := rfl

/-- **the context-aware loop computes the rounds once one round is matched.** -/
theorem loop_iterP2 {X : Type} (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool))
    (cR : List Bool) (g : Ty.D (CT T) -> List X) (step : List X -> X)
    (h : forall y, g (outR2 qf pt xs ys cR y) = g y ++ [step (g y)]) (j : Nat) (y : Ty.D (CT T)) :
    g (decC (CT T) (ptOf (iterL (stepR (Fr2 qf pt)) j
      (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y)))))) = iterP step j (g y) := by
  rw [loop_dec2, itR_rec]
  exact it_iterP (outR2 qf pt xs ys cR) g step h j y

end Found.Pnp3105

#print axioms Found.Pnp3105.F_at2
#print axioms Found.Pnp3105.loop_val2
#print axioms Found.Pnp3105.loop_dec2
#print axioms Found.Pnp3105.outR2_eq
#print axioms Found.Pnp3105.loop_iterP2
