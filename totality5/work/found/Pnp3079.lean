/-
  T330 piece 3079. found/Pnp3079 -- H67 route (i), MagU piece MU3c-15: the round loop with the decoders plugged in.
  If every state in S is a round input (enc (enc (cList xs) c0) (enc (cList ys) [])) and satisfies the loop invariant
  for some bound, then the shape hypothesis of cf_loopR (Pnp3077) holds with the decoders xsS, c0S, ysS of Pnp3078
  (hz_S), so the whole round loop is one program with the seed list, context and candidate list read off each state
  (cf_loopD). What remains are the domain, size and invariant hypotheses.
    * hz_S, cf_loopD.
  CIC dependence: none.
-/
import found.Pnp3077
import found.Pnp3078
namespace Found.Pnp3079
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
open Found.Pnp3033 (roundT)
open Found.Pnp3051 (candW)
open Found.Pnp3052 (GR)
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner candP)
open Found.Pnp3065 (usOf)
open Found.Pnp3067 (stepR)
open Found.Pnp3075 (InvP)
open Found.Pnp3077 (yaS cf_loopR)
open Found.Pnp3078 (xsS c0S ysS hz_dec)

variable {T : Ty}

/-- a state that is a round input. -/
def IsInp (s : List Bool) : Prop :=
  Exists (fun xs => Exists (fun ys => Exists (fun c0 =>
    s = enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) []))))

theorem hz_S (s : List Bool) (h : IsInp s) :
    s = enc (enc (cList (fun x => x) (xsS s)) (c0S s)) (enc (cList (fun x => x) (ysS s)) []) :=
  match h with
  | Exists.intro xs (Exists.intro ys (Exists.intro c0 e)) => by
    rw [e]
    exact hz_dec xs ys c0

/-- **the whole round loop with the decoders.** -/
theorem cf_loopD (R S : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (hIn : forall s, S s -> IsInp s)
    (hR : forall s, S s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf qf pt (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hp : forall s, S s -> forall p, List.Mem p (usOf qf pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil)))))) (jl z) (x0 z)) :=
  cf_loopR R S qf Pt pt hPt D Cc Bh cA cPt hd0 c0S xsS ysS (fun s h => hz_S s (hIn s h)) hR hI
    QW QM QE QK QP hK hp hW hy h8 hM hE x0 jf jl cx cj hjn B Inv h0 hs hb

end Found.Pnp3079

#print axioms Found.Pnp3079.hz_S
#print axioms Found.Pnp3079.cf_loopD
