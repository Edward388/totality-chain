/-
  T330 piece 3176. found/Pnp3176 -- H67 route (i), MagU piece MU3c-28b-6r4: the whole round loop with the query on the
  wider round domain. The loop query QF0 = qfL (qL0 gR hR) of Pnp3175 is one program on D00 = RG0 after reG after dropC
  under NPinP (a theorem hypothesis, never an axiom) (cf_qfLG0), so the answer map is one program on DG0, the lists
  whose query elements lie in D00. Putting it into the context-aware loop cf_loopR2L of Pnp3107 gives the whole round
  loop as one program (cf_loopG0). Unlike D0 of Pnp3166, D00 contains the query element of the empty candidate, so the
  bottom-element condition of the list map can be met (qin0_nil).
    * D00, QF0, DG0, cf_qfLG0, cf_loopG0.
  CIC dependence: none.
-/
import found.Pnp3175
import found.Pnp3166
namespace Found.Pnp3176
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

/-- the domain of the loop query. -/
def D00 (w : List Bool) : Prop := RG0 (Found.Pnp3156.reG (Found.Pnp3111.dropC w))
/-- the loop query on the wider round domain. -/
def QF0 : List Bool -> List Bool := Found.Pnp3111.qfL (qL0 Found.Pnp3160.gR Found.Pnp3160.hR)

/-- **the loop query read through dropC is one program under NPinP.** -/
theorem cf_qfLG0 (hp : NPinP) : CompF D00 QF0 :=
  Found.Pnp3111.cf_qfL (qL0 Found.Pnp3160.gR Found.Pnp3160.hR) (fun z => RG0 (Found.Pnp3156.reG z)) (cf_qLG0 hp)
/-- the lists whose query elements lie in D00. -/
def DG0 (Cc2 : List Bool -> Prop) (Bh2 : PE) (w : List Bool) : Prop :=
  RM D00 Cc2 (fun z => KB (Found.Pnp2676.HitL (QF0 z))) Bh2 w

variable {T : Ty}

/-- **the whole round loop with the context readers is one program under NPinP.** -/
theorem cf_loopG0 (hpN : NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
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
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf2 QF0 pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  Found.Pnp3107.cf_loopR2L R S QF0 Pt pt (DG0 Cc2 Bh2) Cc Bh (cf_ansCD hpN QF0 D00 Cc2 (cf_qfLG0 hpN) Bh2 hd02) cPt hd0 c0 hPt xs ys hz hR hI
    QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3176

#print axioms Found.Pnp3176.cf_qfLG0
#print axioms Found.Pnp3176.cf_loopG0
