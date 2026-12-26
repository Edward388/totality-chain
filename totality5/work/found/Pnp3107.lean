/-
  T330 piece 3107. found/Pnp3107 -- H67 route (i), MagU piece MU3c-25g: the context-aware loop with a local point law.
  cf_loopR2 of Pnp3104 with the round of Pnp3106: the point program Pt has to code the point function only on
  inputs enc (c0 s) y with s a loop state, so a point that reads the point list out of the context can be used
  (cf_loopR2L).
    * cf_loopR2L.
  CIC dependence: none.
-/
import found.Pnp3106
import found.Pnp3077
namespace Found.Pnp3107
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_mono)
open Found.Pnp1001 (mapR RM)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3051 (candW)
open Found.Pnp3052 (GR)
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner)
open Found.Pnp3067 (ptOf ptOf_val stepR cf_ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3071 (cf_loopInv)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS pt_dec)
open Found.Pnp3101 (candP2)
open Found.Pnp3102 (usOf2)
open Found.Pnp3106 (cf_roundC2L)

variable {T : Ty}

/-- **the whole round loop is one program.** -/
theorem cf_loopR2L (R S : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (hPt : forall s, S s -> forall y, Pt (enc (c0 s) y) = cV (vc T (pt (enc (c0 s) y))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall s, S s -> s = enc (enc (cList (fun x => x) (xs s)) (c0 s)) (enc (cList (fun x => x) (ys s)) []))
    (hR : forall s, S s -> RM (fun w => D (inner w)) Cc (candP2 qf Pt) Bh s)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 qf pt (c0 s) (xs s) (ys s)).length <= pe QK s.length)
    (hp : forall s, S s -> forall p, List.Mem p (usOf2 qf pt (c0 s) (xs s) (ys s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0 s) (xs s) (ys s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 qf pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  cf_loopInv R S _ x0 jf jl
    (cf_roundC2L S qf Pt pt c0 hPt D Cc Bh cA cPt hd0 xs ys hz hR ptOf (yaS T)
      (cf_mono _ S _ cf_ptOf (fun _ _ => True.intro))
      (fun s h => match hI s h with
        | Exists.intro Bd (Exists.intro X (Exists.intro cR (Exists.intro Tl hi))) => pt_dec Bd X cR Tl s hi)
      QW QM QE QK QP hK hp hW hy h8 hM hE)
    cx cj hjn B Inv h0 hs hb

end Found.Pnp3107

#print axioms Found.Pnp3107.cf_loopR2L
