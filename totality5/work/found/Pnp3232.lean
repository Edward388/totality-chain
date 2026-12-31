/-
  T330 piece 3232. found/Pnp3232 -- H67 route (i), MagU piece MU3c-28b-6r16c: cf_loopG3 (Pnp3207) with the
  step-indexed invariant of cf_loopInvT (Pnp3227). The agreement of the widened and old candidate lists is carried by a
  separate step-closed invariant J (for the old loop: SShP), so only J needs closure under every step.
    * cf_loopG3T.
  CIC dependence: none.
-/
import found.Pnp3207
import found.Pnp3231
namespace Found.Pnp3232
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
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)
open Found.Pnp3192 (TP SSh cf_loopG2)
open Found.Pnp3206 (fr2_agree iter_agree)
open Found.Pnp3207

theorem cf_loopG3T (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D TP)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hSS : forall s, S s -> SSh s)
    (hPt : forall s, S s -> forall y, Pt (enc (c0S s) y) = cV (vc TP (pt (enc (c0S s) y))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hpb : forall s, S s -> forall p, List.Mem p (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc TP p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> Found.Pnp3051.candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT TP) (yaS TP s))).length <= pe QW s.length /\ Nat.le (yaS TP s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT TP) (yaS TP s)
      (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> Nat -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z 0 (x0 z))
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR (Fr2 QF pt) s))
    (J : List Bool -> List Bool -> Prop) (hJ0 : forall z, R z -> J z (x0 z))
    (hJs : forall z, R z -> forall s, J z s -> J z (stepR (Fr2 QF pt) s))
    (hU : forall z, R z -> forall s, J z s ->
      usOf2 QF0 pt (c0S s) (xsS s) (ysS s) = usOf2 QF pt (c0S s) (xsS s) (ysS s))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (Fr2 QF pt)) (jl z) (x0 z)) := by
  have c := Found.Pnp3231.cf_loopG2T hpN R S Pt pt Bh2 hB2 cPt hSS hPt QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B
    (fun z i s => Inv z i s /\ J z s) (fun z hz => ⟨h0 z hz, hJ0 z hz⟩)
    (fun z hz i s hi h =>
      Eq.mpr (congrArg (fun t => Inv z (i + 1) t /\ J z t) (step_agree pt s (hU z hz s h.2)))
        ⟨hs z hz i s hi h.1, hJs z hz s h.2⟩)
    (fun z hz i s hi h => hb z hz i s hi h.1)
  exact Found.Owf219.cf_ext R _ _ c (fun z hz => (iter_agree (Fr2 QF0 pt) (Fr2 QF pt) (J z)
    (fun s h => fr2_agree pt s (hU z hz s h)) (fun s h => hJs z hz s h) (jl z) (x0 z) (hJ0 z hz)).symm)

end Found.Pnp3232

#print axioms Found.Pnp3232.cf_loopG3T
