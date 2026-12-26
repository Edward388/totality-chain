/-
  T330 piece 3081. found/Pnp3081 -- H67 route (i), MagU piece MU3c-17: the round loop under the round-input invariant.
  On the round input with seed list xs, candidate list ys and context enc (code of y) cR the decoders give back
  y, xs, ys and the context (dec_at). So one round sends such a state to the code of outR y, the round's value on
  (y, usOf ... (enc (code of y) cR) xs ys) (F_at). If the candidate list is not empty and every candidate's
  (count, point) satisfies Bd z, then Bd z is kept (round_bd of Pnp3075) and the invariant InvL of Pnp3080 is kept;
  with S the states satisfying InvL for some z, the whole loop is one program (cf_loopL). What remains are the domain
  and size hypotheses on S and the candidate bounds.
    * Fr, outR, dec_at, F_at, cf_loopL.
  CIC dependence: none.
-/
import found.Pnp3080
namespace Found.Pnp3081
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Pnp1001 (RM)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL)
open Found.Pnp3033 (roundT)
open Found.Pnp3051 (candW)
open Found.Pnp3052 (GR)
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner candP)
open Found.Pnp3065 (usOf)
open Found.Pnp3067 (stepR ptOf_val)
open Found.Pnp3069 (st)
open Found.Pnp3075 (round_bd)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS xsS_val c0S_val ysS_val)
open Found.Pnp3079 (cf_loopD)
open Found.Pnp3080 (InvL invL_inp invL_invP invL_step)

variable {T : Ty}

/-- the round on a state. -/
def Fr (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (s : List Bool) : List Bool :=
  cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil))))

/-- the round's value from the point y. -/
def outR (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) : Ty.D (CT T) :=
  den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons y (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (enc (cV (vc (CT T) y)) cR) xs ys) Env.nil))

theorem yaS_at (xs ys : List (List Bool)) (cR : List Bool) (y : Ty.D (CT T)) :
    yaS T (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) = y := by
  exact (congrArg (decC (CT T)) (ptOf_val (cList (fun x => x) xs) (cV (vc (CT T) y)) cR (enc (cList (fun x => x) ys) []))).trans
    (decC_ok (CT T) y)

/-- **one round on an invariant state.** -/
theorem F_at (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (xs ys : List (List Bool)) (cR : List Bool)
    (y : Ty.D (CT T)) :
    Fr qf pt (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))) =
      cV (vc (CT T) (outR qf pt xs ys cR y)) := by
  show cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
    (Env.cons (yaS T (st (cList (fun x => x) xs) cR (enc (cList (fun x => x) ys) []) (cV (vc (CT T) y))))
      (Env.cons (t := .list (.prod (.list .bool) T))
        (usOf qf pt (c0S (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))
          (xsS (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))
          (ysS (Found.Pnp3078.inp xs ys (enc (cV (vc (CT T) y)) cR)))) Env.nil)))) = _
  rw [yaS_at, c0S_val, xsS_val, ysS_val]
  rfl

/-- **the whole round loop under the round-input invariant.** -/
theorem cf_loopL (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (Bd : List Bool -> Ty.D (CT T) -> Prop) (xsF ysF : List Bool -> List (List Bool)) (cRF : List Bool -> List Bool)
    (hne : forall z, R z -> forall y, Bd z y -> usOf qf pt (enc (cV (vc (CT T) y)) (cRF z)) (xsF z) (ysF z) ≠ [])
    (hc : forall z, R z -> forall y, Bd z y -> forall a q,
      List.Mem (a, q) (usOf qf pt (enc (cV (vc (CT T) y)) (cRF z)) (xsF z) (ysF z)) -> Bd z (cntL a, q))
    (QW QM QE QK QP : PE) (B : PE)
    (hR : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (hK : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> (usOf qf pt (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hp : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> forall p, List.Mem p (usOf qf pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> 8 <= pe QW s.length)
    (hM : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (hL : forall z, R z -> forall s, InvL (Bd z) (xsF z) (ysF z) (cRF z) s -> s.length <= pe B z.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z))
    (h0 : forall z, R z -> InvL (Bd z) (xsF z) (ysF z) (cRF z) (x0 z)) :
    CompF R (fun z => iterL (stepR (Fr qf pt)) (jl z) (x0 z)) :=
  cf_loopD R (fun s => Exists (fun z => R z /\ InvL (Bd z) (xsF z) (ysF z) (cRF z) s)) qf Pt pt hPt D Cc Bh cA cPt hd0
    (fun s h => Exists.elim h (fun _ hz => invL_inp _ _ _ _ s hz.2))
    (fun s h => Exists.elim h (fun z hz => hR z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz =>
      Exists.intro (Bd z) (Exists.intro _ (Exists.intro _ (Exists.intro _ (invL_invP _ _ _ _ s hz.2))))))
    QW QM QE QK QP
    (fun s h => Exists.elim h (fun z hz => hK z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => hp z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => hW z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => hy z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => h8 z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => hM z hz.1 s hz.2))
    (fun s h => Exists.elim h (fun z hz => hE z hz.1 s hz.2))
    x0 jf jl cx cj hjn B (fun z s => InvL (Bd z) (xsF z) (ysF z) (cRF z) s) h0
    (fun z hz s hs => invL_step (Bd z) (xsF z) (ysF z) (cRF z) (Fr qf pt) (outR qf pt (xsF z) (ysF z) (cRF z))
      (fun y _ => F_at qf pt (xsF z) (ysF z) (cRF z) y)
      (fun y hy => round_bd (Bd z) y _ (hne z hz y hy) (hc z hz y hy)) s hs)
    (fun z hz s hs => And.intro (Exists.intro z (And.intro hz hs)) (hL z hz s hs))

end Found.Pnp3081

#print axioms Found.Pnp3081.yaS_at
#print axioms Found.Pnp3081.F_at
#print axioms Found.Pnp3081.cf_loopL
