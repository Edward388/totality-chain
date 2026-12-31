/-
  T330 piece 3231. found/Pnp3231 -- H67 route (i), MagU piece MU3c-28b-6r16c: cf_loopG2 (Pnp3192) with the step-indexed
  invariant of cf_loopInvT (Pnp3227): h0 at index 0, hs and hb only for indices below jl z.
    * cf_loopG2T.
  CIC dependence: none.
-/
import found.Pnp3192
import found.Pnp3230
import found.Pnp3229
namespace Found.Pnp3231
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
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3176 (QF0 cf_loopG0)
open Found.Pnp3178 (Cc2P CcP)
open Found.Pnp3184 (BhE)
open Found.Pnp3185 (hR_shw)
open Found.Pnp3191 (loopSh_inv)
open Found.Pnp3192

theorem cf_loopG2T (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D TP)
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
    (hs : forall z, R z -> forall i s, i < jl z -> Inv z i s -> Inv z (i + 1) (stepR (fun s => cV (vc (CT TP) (den (roundT (Tm.var (G := GR [] TP) .z) (Tm.var (G := GR [] TP) (.s .z)))
      (Env.cons (yaS TP s) (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil))))) s))
    (hb : forall z, R z -> forall i s, i < jl z -> Inv z i s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT TP) (den (roundT (Tm.var (G := GR [] TP) .z) (Tm.var (G := GR [] TP) (.s .z)))
      (Env.cons (yaS TP s) (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil)))))) (jl z) (x0 z)) :=
  Found.Pnp3229.cf_loopG0T hpN R S Pt pt CcP Cc2P (BhE QM QP) Bh2 (fun c h => Found.Pnp3178.hd02_of c h) cPt
    (fun c h => Found.Pnp3178.hd0_of Bh2 hB2 c h) c0S hPt xsS ysS
    (fun s hs => match hSS s hs with
      | ⟨M, T, n, L, l, hh, gs, rest, ys, Bd, hMg, hg0, hsel, hys, hBd, hinv⟩ =>
        (loopSh_inv M T n L l hh gs rest ys hMg hg0 hsel hys Bd hBd s hinv).2)
    (fun s hs => match hSS s hs with
      | ⟨M, T, n, L, l, hh, gs, rest, ys, Bd, hMg, hg0, hsel, hys, hBd, hinv⟩ =>
        hR_shw Pt pt Bh2 hB2 QM QP M (c0S s) (xsS s) (ysS s) s
          (loopSh_inv M T n L l hh gs rest ys hMg hg0 hsel hys Bd hBd s hinv).2
          (loopSh_inv M T n L l hh gs rest ys hMg hg0 hsel hys Bd hBd s hinv).1 (hPt s hs) (hpb s hs))
    (fun s hs => match hSS s hs with
      | ⟨_, _, _, _, _, _, _, _, _, Bd, _, _, _, _, _, hinv⟩ =>
        ⟨Bd, _, _, _, hinv⟩)
    QW QM QE QK QP hK hpb hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3231

#print axioms Found.Pnp3231.cf_loopG2T
