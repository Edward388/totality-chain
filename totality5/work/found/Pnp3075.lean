/-
  T330 piece 3075. found/Pnp3075 -- H67 route (i), MagU piece MU3c-12: the loop invariant is kept.
  InvP Bd X cR Tl s says that s is a loop state whose current point is the code of a value y with Bd y. If the round
  F sends such a state to the code of out y and Bd is kept by out, then one loop step keeps InvP (inv_step, by the
  shape lemma of Pnp3071). For the real round, out y is the value of roundT on (y, us); it satisfies Bd whenever the
  candidate list us is not empty and every candidate's (count, point) satisfies Bd (round_bd, from round_pres of
  Pnp3073), whatever y was.
    * InvP, inv_step, round_bd.
  CIC dependence: none.
-/
import found.Pnp3071
import found.Pnp3073
import found.Pnp3052
namespace Found.Pnp3075
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3071 (shape_step)
open Found.Pnp3073 (round_pres)

variable {T : Ty}

/-- a loop state whose current point is the code of a value satisfying Bd. -/
def InvP (Bd : Ty.D (CT T) -> Prop) (X cR Tl s : List Bool) : Prop :=
  Exists (fun y : Ty.D (CT T) => s = st X cR Tl (cV (vc (CT T) y)) /\ Bd y)

/-- **one loop step keeps the invariant.** -/
theorem inv_step (Bd : Ty.D (CT T) -> Prop) (X cR Tl : List Bool) (F : List Bool -> List Bool)
    (out : Ty.D (CT T) -> Ty.D (CT T))
    (hF : forall y, Bd y -> F (st X cR Tl (cV (vc (CT T) y))) = cV (vc (CT T) (out y)))
    (hout : forall y, Bd y -> Bd (out y)) (s : List Bool) (hs : InvP Bd X cR Tl s) :
    InvP Bd X cR Tl (stepR F s) :=
  match hs with
  | Exists.intro y hy => Exists.intro (out y) (And.intro (by
      rw [hy.1, shape_step F X cR Tl (cV (vc (CT T) y)), hF y hy.2]) (hout y hy.2))

/-- **the round's output satisfies Bd when every candidate does.** -/
theorem round_bd (Bd : Ty.D (CT T) -> Prop) (y : Ty.D (CT T)) (us : List (List Bool × Ty.D T)) (h : us ≠ [])
    (hc : forall a q, List.Mem (a, q) us -> Bd (cntL a, q)) :
    Bd (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons y (Env.cons (t := .list (.prod (.list .bool) T)) us Env.nil))) :=
  round_pres (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z))
    (Env.cons y (Env.cons (t := .list (.prod (.list .bool) T)) us Env.nil)) h Bd hc

end Found.Pnp3075

#print axioms Found.Pnp3075.inv_step
#print axioms Found.Pnp3075.round_bd
