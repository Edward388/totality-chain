/-
  T330 piece 3229. found/Pnp3229 -- H67 route (i), MagU piece MU3c-28b-6r16c: cf_loopG0 (Pnp3176) with the step-indexed
  invariant of cf_loopInvT (Pnp3227): h0 at index 0, hs and hb only for indices below jl z.
    * cf_loopG0T.
  CIC dependence: none.
-/
import found.Pnp3176
import found.Pnp3228
namespace Found.Pnp3229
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
open Found.Pnp3035 (NPinP)
open Found.Pnp3056 (KB)
open Found.Pnp3175 (RG0 qL0 cf_qLG0)
open Found.Pnp3164 (cf_ansCD)
open Found.Pnp3176
variable {T : Ty}

theorem cf_loopG0T (hpN : NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (Cc Cc2 : List Bool -> Prop) (Bh Bh2 : PE) (hd02 : forall c, Cc2 c -> D00 (enc c (enc [] [])))
    (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> DG0 Cc2 Bh2 (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (hPt : forall s, S s -> forall y, Pt (enc (c0 s) y) = cV (vc T (pt (enc (c0 s) y))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall s, S s -> s = enc (enc (cList (fun x => x) (xs s)) (c0 s)) (enc (cList (fun x => x) (ys s)) []))
    (hR : forall s, S s -> RM (fun w => DG0 Cc2 Bh2 (inner w)) Cc (candP2 QF0 Pt) Bh s)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF0 pt (c0 s) (xs s) (ys s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF0 pt (c0 s) (xs s) (ys s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> Nat -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z 0 (x0 z))
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  Found.Pnp3228.cf_loopR2LT R S QF0 Pt pt (DG0 Cc2 Bh2) Cc Bh (cf_ansCD hpN QF0 D00 Cc2 (cf_qfLG0 hpN) Bh2 hd02) cPt hd0 c0 hPt xs ys hz hR hI
    QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3229

#print axioms Found.Pnp3229.cf_loopG0T
