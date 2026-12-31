/-
  T330 piece 3192. found/Pnp3192 -- H67 route (i), MagU piece MU3c-28b-6r11: the wider loop from the invariant. SSh s
  says that s satisfies the loop invariant InvP (Pnp3075) for some seed count M, seed table context, candidate list
  ys and bound Bd that keeps the points of the padded length, with the side conditions of Pnp3180. On such states
  the decoders xsS, c0S, ysS (Pnp3078) give the shape equation and LoopSh (Pnp3191.loopSh_inv), hence the list-map
  condition (Pnp3185.hR_shw) and the invariant hypothesis. So cf_loopG2 is the wider loop cf_loopG0 (Pnp3176) with
  the decoders as xs, c0, ys, the candidate bound BhE QM QP, the bottom conditions of Pnp3178, and the hypotheses
  hz, hR, hI replaced by SSh at loop states.
    * SSh, cf_loopG2.
  CIC dependence: none.
-/
import found.Pnp3191
namespace Found.Pnp3192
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

abbrev TP : Ty := .list (.list .bool)

/-- a loop state with the invariant for a seed table context. -/
def SSh (s : List Bool) : Prop :=
  Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
  Exists fun ys : List (List Bool) => Exists fun Bd : Ty.D (CT TP) -> Prop =>
    M <= gs.length /\ 0 < gs.length /\
    (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
    (forall y, y ∈ ys -> y.length = 0 \/ pow2 y.length = T.length) /\
    (forall y, Bd y -> forall q, List.Mem q (revL y.2) -> pow2 q.length = T.length) /\
    InvP Bd (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))
      (enc (cList (fun x => x) ys) []) s

/-- **the wider loop from the invariant.** -/
theorem cf_loopG2 (hpN : Found.Pnp3035.NPinP) (R S : List Bool -> Prop) (Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D TP)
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
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT TP) (den (roundT (Tm.var (G := GR [] TP) .z) (Tm.var (G := GR [] TP) (.s .z)))
      (Env.cons (yaS TP s) (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT TP) (den (roundT (Tm.var (G := GR [] TP) .z) (Tm.var (G := GR [] TP) (.s .z)))
      (Env.cons (yaS TP s) (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 QF0 pt (c0S s) (xsS s) (ysS s)) Env.nil)))))) (jl z) (x0 z)) :=
  cf_loopG0 hpN R S Pt pt CcP Cc2P (BhE QM QP) Bh2 (fun c h => Found.Pnp3178.hd02_of c h) cPt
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

end Found.Pnp3192

#print axioms Found.Pnp3192.cf_loopG2
