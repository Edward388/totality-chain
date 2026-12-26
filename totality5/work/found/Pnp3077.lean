/-
  T330 piece 3077. found/Pnp3077 -- H67 route (i), MagU piece MU3c-13b: the whole round loop as one program.
  On a loop state with the invariant InvP (Pnp3075), the current point is the code of the decoded value
  ya s = decC (ptOf s) (pt_dec, by decC_ok of Pnp3076). So the hypothesis hY of the round (Pnp3065) holds on such
  states with Y = ptOf, and the round can be plugged into the loop under the invariant (Pnp3071): if the states met
  are in S, each satisfies InvP for some bound, and the remaining round hypotheses hold on S, then the whole loop of
  jl z rounds is one program (cf_loopR).
    * yaS, pt_dec, cf_loopR.
  CIC dependence: none.
-/
import found.Pnp3065
import found.Pnp3071
import found.Pnp3075
import found.Pnp3076
namespace Found.Pnp3077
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
open Found.Pnp3060 (inner candP)
open Found.Pnp3065 (usOf cf_roundC)
open Found.Pnp3067 (ptOf ptOf_val stepR cf_ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3071 (cf_loopInv)
open Found.Pnp3075 (InvP)
open Found.Pnp3076 (decC decC_ok)

variable {T : Ty}

/-- the decoded current point of a state. -/
def yaS (T : Ty) (s : List Bool) : Ty.D (CT T) := decC (CT T) (ptOf s)

/-- **on an invariant state the current point is the code of the decoded value.** -/
theorem pt_dec (Bd : Ty.D (CT T) -> Prop) (X cR Tl s : List Bool) (h : InvP Bd X cR Tl s) :
    ptOf s = cV (vc (CT T) (yaS T s)) :=
  match h with
  | Exists.intro y hy => by
    have e : ptOf s = cV (vc (CT T) y) := by rw [hy.1]; exact ptOf_val X _ cR Tl
    show ptOf s = cV (vc (CT T) (decC (CT T) (ptOf s)))
    rw [e, decC_ok (CT T) y]

/-- **the whole round loop is one program.** -/
theorem cf_loopR (R S : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (c0 : List Bool -> List Bool) (xs ys : List Bool -> List (List Bool))
    (hz : forall s, S s -> s = enc (enc (cList (fun x => x) (xs s)) (c0 s)) (enc (cList (fun x => x) (ys s)) []))
    (hR : forall s, S s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (hI : forall s, S s -> Exists (fun Bd : Ty.D (CT T) -> Prop => Exists (fun X => Exists (fun cR => Exists (fun Tl =>
      InvP Bd X cR Tl s)))))
    (QW QM QE QK QP : PE)
    (hK : forall s, S s -> (usOf qf pt (c0 s) (xs s) (ys s)).length <= pe QK s.length)
    (hp : forall s, S s -> forall p, List.Mem p (usOf qf pt (c0 s) (xs s) (ys s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall s, S s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall s, S s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall s, S s -> 8 <= pe QW s.length) (hM : forall s, S s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall s, S s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0 s) (xs s) (ys s)) Env.nil)))).length <= pe QE s.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (Inv : List Bool -> List Bool -> Prop)
    (h0 : forall z, R z -> Inv z (x0 z))
    (hs : forall z, R z -> forall s, Inv z s -> Inv z (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0 s) (xs s) (ys s)) Env.nil))))) s))
    (hb : forall z, R z -> forall s, Inv z s -> S s /\ s.length <= pe B z.length) :
    CompF R (fun z => iterL (stepR (fun s => cV (vc (CT T) (den (roundT (Tm.var (G := GR [] T) .z) (Tm.var (G := GR [] T) (.s .z)))
      (Env.cons (yaS T s) (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0 s) (xs s) (ys s)) Env.nil)))))) (jl z) (x0 z)) :=
  cf_loopInv R S _ x0 jf jl
    (cf_roundC S qf Pt pt hPt D Cc Bh cA cPt hd0 c0 xs ys hz hR ptOf (yaS T)
      (cf_mono _ S _ cf_ptOf (fun _ _ => True.intro))
      (fun s h => match hI s h with
        | Exists.intro Bd (Exists.intro X (Exists.intro cR (Exists.intro Tl hi))) => pt_dec Bd X cR Tl s hi)
      QW QM QE QK QP hK hp hW hy h8 hM hE)
    cx cj hjn B Inv h0 hs hb

end Found.Pnp3077

#print axioms Found.Pnp3077.pt_dec
#print axioms Found.Pnp3077.cf_loopR
