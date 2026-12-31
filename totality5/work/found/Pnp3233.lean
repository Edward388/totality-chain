/-
  T330 piece 3233. found/Pnp3233 -- H67 route (i), MagU piece MU3c-28b-6r16c: cf_loopG4 (Pnp3211) with the
  step-indexed invariant: the agreement invariant of cf_loopG3T (Pnp3232) is SShP, kept by every step (sshP_step), and
  the widened and old candidate lists agree on it (hU_shP).
    * cf_loopG4T.
  CIC dependence: none.
-/
import found.Pnp3211
import found.Pnp3232
namespace Found.Pnp3233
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
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh)
open Found.Pnp3207 (cf_loopG3)
open Found.Pnp3208 (SShP hU_shP)
open Found.Pnp3210 (sshP_step)
open Found.Pnp3211

theorem cf_loopG4T (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hSS : forall s, S s -> SSh s)
    (hPt : forall s, S s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF0 (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF0 (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc TP p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> Found.Pnp3051.candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT TP) (yaS TP s))).length <= pe QW s.length /\ Nat.le (yaS TP s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT TP) (yaS TP s)
      (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> Nat -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z 0 (x0 z))
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z))) s))
    (hP0 : forall z, R z -> SShP (x0 z))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0 z)) :=
  Found.Pnp3232.cf_loopG3T hpN R S Pt (ptL (P := .list .bool) (fun z => z)) Bh2 hB2 cPt hSS hPt QW QM QE QK QP hK hpb hW hy h8 hM hE
    x0 jf jl cx cj hjn B Inv h0 hs (fun _ s => SShP s) hP0 (fun _ _ s h => sshP_step s h)
    (fun _ _ s h => hU_shP (ptL (P := .list .bool) (fun z => z)) s h) hb

end Found.Pnp3233

#print axioms Found.Pnp3233.cf_loopG4T
