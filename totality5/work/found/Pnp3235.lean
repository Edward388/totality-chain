/-
  T330 piece 3235. found/Pnp3235 -- H67 route (i), MagU piece MU3c-28b-6r16c: cf_loopG6 (Pnp3224) with the step-indexed
  invariant of cf_loopInvT (Pnp3227): h0 at index 0, hs and hb only for indices below jl z.
    * cf_loopG6T.
  CIC dependence: none.
-/
import found.Pnp3224
import found.Pnp3234
namespace Found.Pnp3235
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp3028 (CT)
open Found.Pnp3033 (roundT)
open Found.Pnp3052 (GR)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3208 (SShP)
open Found.Pnp3210 (BdT)
open Found.Pnp3213 (cf_loopG5)
open Found.Pnp3224

theorem cf_loopG6T (hpN : Found.Pnp3035.NPinP) (R : List Bool -> Prop) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> Nat -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z 0 (x0 z))
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) s))
    (hst : forall z, R z -> Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
      Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
      Exists fun pts : List (List Bool) =>
        x0 z = (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) []) (cV (vc (CT TP) (((0 : Nat), []) : Ty.D (CT TP))))) /\ M <= gs.length /\ 0 < gs.length /\
        (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
        (forall y, List.Mem y pts -> pow2 y.length = T.length))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> SShP s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0 z)) :=
  Found.Pnp3234.cf_loopG5T hpN R SShP Pt Bh2 hB2 cPt (fun s h => Found.Pnp3208.sshP_ssh s h) hPt QWl .x envFPE .x P37
    (fun s h => Found.Pnp3217.hK_shP QF0 _ s h)
    (fun s h => Found.Pnp3222.hpb_full QF0 s h)
    (fun s _ => w_cand s.length)
    (fun s h => And.intro (Nat.le_trans (Found.Pnp3223.hy_full s h).1 (w_x s.length)) (Found.Pnp3223.hy_full s h).2)
    (fun s _ => w_8 s.length) (fun s _ => w_M s.length)
    (fun s h => Found.Pnp3223.hE_full QF0 s h)
    x0 jf jl cx cj hjn B Inv h0 hs hst hb

end Found.Pnp3235

#print axioms Found.Pnp3235.cf_loopG6T
