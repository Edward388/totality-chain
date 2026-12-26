/-
  T330 piece 3083. found/Pnp3083 -- H67 route (i), MagU piece MU3c-18b: the round loop with the candidate bound.
  With the bound Bd z := BdS |xsF z| (PB z) of Pnp3082 (count at most the number of seeds, point in PB z), the
  hypotheses hne and hc of cf_loopL (Pnp3081) follow from: the candidate list ysF z is not empty, and every candidate
  point lies in PB z. So the whole loop is one program with only the domain and size hypotheses left (cf_loopB).
    * Bd, cf_loopB.
  CIC dependence: none.
-/
import found.Pnp3082
namespace Found.Pnp3083
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Pnp1001 (RM)
open Found.Pnp3028 (CT)
open Found.Pnp3051 (candW)
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner candP)
open Found.Pnp3065 (usOf)
open Found.Pnp3067 (stepR)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3080 (InvL)
open Found.Pnp3081 (Fr cf_loopL)
open Found.Pnp3082 (BdS hc_usOf usOf_ne)

variable {T : Ty}

/-- the bound of the loop at input z. -/
def Bd (PB : List Bool -> Ty.D T -> Prop) (xsF : List Bool -> List (List Bool)) (z : List Bool) : Ty.D (CT T) -> Prop :=
  BdS (xsF z).length (PB z)

/-- **the whole round loop with the candidate bound.** -/
theorem cf_loopB (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (PB : List Bool -> Ty.D T -> Prop) (xsF ysF : List Bool -> List (List Bool)) (cRF : List Bool -> List Bool)
    (hne : forall z, R z -> ysF z ≠ [])
    (hpb : forall z, R z -> forall y, List.Mem y (ysF z) -> PB z (pt y))
    (QW QM QE QK QP : PE) (B : PE)
    (hR : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (hK : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> (usOf qf pt (c0S s) (xsS s) (ysS s)).length <= pe QK s.length)
    (hp : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> forall p, List.Mem p (usOf qf pt (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= pe QM s.length /\ (cV (vc T p.2)).length <= pe QP s.length)
    (hW : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> candW (pe QK s.length) (pe QM s.length) (pe QP s.length) <= pe QW s.length)
    (hy : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> (cV (vc (CT T) (yaS T s))).length <= pe QW s.length /\ Nat.le (yaS T s).1 (pe QM s.length))
    (h8 : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> 8 <= pe QW s.length)
    (hM : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> 6 * pe QM s.length + 2 <= pe QW s.length)
    (hE : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= pe QE s.length)
    (hL : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> s.length <= pe B z.length)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z))
    (h0 : forall z, R z -> InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) (x0 z)) :
    CompF R (fun z => iterL (stepR (Fr qf pt)) (jl z) (x0 z)) :=
  cf_loopL R qf Pt pt hPt D Cc Bh cA cPt hd0 (Bd PB xsF) xsF ysF cRF
    (fun z hz _ _ => usOf_ne qf pt _ (xsF z) (ysF z) (hne z hz))
    (fun z hz _ _ => hc_usOf qf pt _ (xsF z) (ysF z) (xsF z).length (Nat.le_refl _) (PB z) (hpb z hz))
    QW QM QE QK QP B hR hK hp hW hy h8 hM hE hL x0 jf jl cx cj hjn h0

end Found.Pnp3083

#print axioms Found.Pnp3083.cf_loopB
