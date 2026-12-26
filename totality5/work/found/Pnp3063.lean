/-
  T330 piece 3063. found/Pnp3063 -- H67 route (i), MagU piece MU3c-6: one round from programs for its two inputs.
  The environment (current point, candidate list) has code enc (code of y0) (enc (code of us) NIL) (env2_val), built
  from programs Y and U by pairing (cf_env2). So if Y computes the code of the current point and U the code of the
  candidate list on R, and the size bounds of cf_round_env hold, one round of the decider is a program whose output is
  the code of the round's choice (cf_round2).
    * env2_val, cf_env2, cf_round2.
  CIC dependence: none.
-/
import found.Pnp3061
import found.Pnp3052
namespace Found.Pnp3063
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp271 (cf_const)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3051 (candW)
open Found.Pnp3052 (GR cf_round_env)

variable {T : Ty}

theorem env2_val (a : Ty.D (CT T)) (u : Ty.D (.list (.prod (.list .bool) T))) :
    cV (envCode (Env.cons (t := CT T) a (Env.cons (t := .list (.prod (.list .bool) T)) u Env.nil))) =
      enc (cV (vc (CT T) a)) (enc (cV (vc (.list (.prod (.list .bool) T)) u)) NIL) := rfl

theorem cf_env2 (P : List Bool -> Prop) (Y U : List Bool -> List Bool) (cY : CompF P Y) (cU : CompF P U) :
    CompF P (fun z => enc (Y z) (enc (U z) NIL)) :=
  cf_cons2 P Y _ cY (cf_cons2 P U _ cU (cf_const P NIL))

/-- **one round from programs for the current point and the candidate list.** -/
theorem cf_round2 (R : List Bool -> Prop) (Y U : List Bool -> List Bool) (ya : List Bool -> Ty.D (CT T))
    (us : List Bool -> List (List Bool × Ty.D T)) (QW QM QE QK QP : PE)
    (cY : CompF R Y) (cU : CompF R U)
    (hY : forall z, R z -> Y z = cV (vc (CT T) (ya z)))
    (hU : forall z, R z -> U z = cV (vc (.list (.prod (.list .bool) T)) (us z)))
    (hK : forall z, R z -> (us z).length <= pe QK z.length)
    (hp : forall z, R z -> forall p, List.Mem p (us z) -> p.1.length <= pe QM z.length /\ (cV (vc T p.2)).length <= pe QP z.length)
    (hW : forall z, R z -> candW (pe QK z.length) (pe QM z.length) (pe QP z.length) <= pe QW z.length)
    (hy : forall z, R z -> (cV (vc (CT T) (ya z))).length <= pe QW z.length /\ Nat.le (ya z).1 (pe QM z.length))
    (h8 : forall z, R z -> 8 <= pe QW z.length) (hM : forall z, R z -> 6 * pe QM z.length + 2 <= pe QW z.length)
    (hE : forall z, R z -> (cV (envCode (Env.cons (t := CT T) (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (us z) Env.nil)))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (us z) Env.nil))))) :=
  cf_round_env R (fun z => enc (Y z) (enc (U z) NIL)) ya us (fun _ => Env.nil) QW QM QE QK QP
    (cf_env2 R Y U cY cU)
    (fun z hz => by rw [hY z hz, hU z hz]; rfl)
    hK hp hW hy h8 hM hE

end Found.Pnp3063

#print axioms Found.Pnp3063.env2_val
#print axioms Found.Pnp3063.cf_env2
#print axioms Found.Pnp3063.cf_round2
