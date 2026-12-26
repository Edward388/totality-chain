/-
  T330 piece 3166. found/Pnp3166 -- H67 route (i), MagU piece MU3c-28b-6o: the whole round loop with the context
  readers. The loop query QF = qfL (qL gR hR) of Pnp3164 is one program on D0 = RG after reG after dropC under NPinP (a
  theorem hypothesis, never an axiom), so the answer map of the loop is one program on DG, the lists whose query
  elements lie in D0 (cf_ansCD). Putting this answer map into the context-aware loop cf_loopR2L of Pnp3107 gives the
  whole round loop with the context readers as one program (cf_loopG); what is left is that every candidate query
  element of a loop state lies in D0 (the hypothesis hR, discharged next from rg_of).
    * D0, QF, DG, cf_loopG.
  CIC dependence: none.
-/
import found.Pnp3164
import found.Pnp3107
namespace Found.Pnp3166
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
open Found.Pnp3162 (RG)
open Found.Pnp3164 (cf_ansCD cf_qfLG)

/-- the domain of the loop query. -/
def D0 (w : List Bool) : Prop := RG (Found.Pnp3156.reG (Found.Pnp3111.dropC w))
/-- the loop query with the context readers. -/
def QF : List Bool -> List Bool := Found.Pnp3111.qfL (Found.Pnp3156.qL Found.Pnp3160.gR Found.Pnp3160.hR)
/-- the lists whose query elements lie in D0. -/
def DG (Cc2 : List Bool -> Prop) (Bh2 : PE) (w : List Bool) : Prop :=
  RM D0 Cc2 (fun z => KB (Found.Pnp2676.HitL (QF z))) Bh2 w

variable {T : Ty}

/-- **the whole round loop with the context readers is one program under NPinP.** -/
theorem cf_loopG (hpN : NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (Cc Cc2 : List Bool -> Prop) (Bh Bh2 : PE) (hd02 : forall c, Cc2 c -> D0 (enc c (enc [] [])))
    (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> DG Cc2 Bh2 (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (hPt : forall s, S s -> forall y, Pt (enc (c0 s) y) = cV (vc T (pt (enc (c0 s) y))))
    (xs ys : List Bool -> List (List Bool))
    (hz : forall s, S s -> s = enc (enc (cList (fun x => x) (xs s)) (c0 s)) (enc (cList (fun x => x) (ys s)) []))
    (hR : forall s, S s -> RM (fun w => DG Cc2 Bh2 (inner w)) Cc (candP2 QF Pt) Bh s)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF pt (c0 s) (xs s) (ys s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF pt (c0 s) (xs s) (ys s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF pt (c0 s) (xs s) (ys s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  Found.Pnp3107.cf_loopR2L R S QF Pt pt (DG Cc2 Bh2) Cc Bh (cf_ansCD hpN QF D0 Cc2 (cf_qfLG hpN) Bh2 hd02) cPt hd0 c0 hPt xs ys hz hR hI
    QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3166

#print axioms Found.Pnp3166.cf_loopG
