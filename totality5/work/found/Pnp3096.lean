/-
  T330 piece 3096. found/Pnp3096 -- H67 route (i), MagU piece MU3c-23: the round loop from the starting state.
  cf_loopP (Pnp3093) with the starting state x0S of Pnp3094 (one program by cf_x0S, invariant by h0_x0S) and the
  point-code bound from the input (hPQ_of of Pnp3095, using a context of at least |z| bits). So the whole round loop
  from the starting state is one program (cf_loopZ) under: the domain hypothesis, a nonempty candidate list, candidate
  points in PB with code length at most PF z, polynomial bounds in |z| on the counts, lengths and PF z, a context of at
  least |z| bits, a starting point in the bound, and programs for the parts of the starting state.
    * cf_loopZ.
  CIC dependence: none.
-/
import found.Pnp3095
namespace Found.Pnp3096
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
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner candP)
open Found.Pnp3067 (stepR)
open Found.Pnp3080 (InvL)
open Found.Pnp3081 (Fr)
open Found.Pnp3083 (Bd)
open Found.Pnp3093 (cf_loopP)
open Found.Pnp3094 (x0S cf_x0S h0_x0S)
open Found.Pnp3095 (hPQ_of)

variable {T : Ty}

/-- **the whole round loop from the starting state.** -/
theorem cf_loopZ (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (PB : List Bool -> Ty.D T -> Prop) (xsF ysF : List Bool -> List (List Bool)) (cRF : List Bool -> List Bool)
    (hne : forall z, R z -> ysF z ≠ [])
    (hpb : forall z, R z -> forall y, List.Mem y (ysF z) -> PB z (pt y))
    (PF LF KF : List Bool -> Nat) (Qx Qy QL QK Qp Qc : PE)
    (hPF : forall z, R z -> forall q, PB z q -> (cV (vc T q)).length <= PF z)
    (hzc : forall z, R z -> z.length <= (cRF z).length)
    (hx : forall z, R z -> forall x, List.Mem x (xsF z) -> x.length <= LF z)
    (hy : forall z, R z -> forall y, List.Mem y (ysF z) -> y.length <= KF z)
    (b1 : forall z, R z -> (xsF z).length <= pe Qx z.length) (b2 : forall z, R z -> (ysF z).length <= pe Qy z.length)
    (b4 : forall z, R z -> LF z <= pe QL z.length) (b5 : forall z, R z -> KF z <= pe QK z.length)
    (b6 : forall z, R z -> PF z <= pe Qp z.length) (b7 : forall z, R z -> (cRF z).length <= pe Qc z.length)
    (hR : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (y0 : List Bool -> Ty.D (CT T)) (hb0 : forall z, R z -> Bd PB xsF z (y0 z))
    (cX : CompF R (fun z => cList (fun x => x) (xsF z))) (cY : CompF R (fun z => cV (vc (CT T) (y0 z))))
    (cC : CompF R cRF) (cZ : CompF R (fun z => cList (fun x => x) (ysF z)))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) :
    CompF R (fun z => iterL (stepR (Fr qf pt)) (jl z)
      (x0S (fun z => cList (fun x => x) (xsF z)) (fun z => cV (vc (CT T) (y0 z))) cRF (fun z => cList (fun x => x) (ysF z)) z)) :=
  cf_loopP R qf Pt pt hPt D Cc Bh cA cPt hd0 PB xsF ysF cRF hne hpb PF LF KF Qp Qx Qy QL QK Qp Qc hPF
    (fun z hz s h => hPQ_of _ (xsF z) (ysF z) (cRF z) s z h (hzc z hz) (PF z) Qp (b6 z hz))
    hx hy b1 b2 b4 b5 b6 b7 hR
    (x0S (fun z => cList (fun x => x) (xsF z)) (fun z => cV (vc (CT T) (y0 z))) cRF (fun z => cList (fun x => x) (ysF z)))
    jf jl (cf_x0S R _ _ _ _ cX cY cC cZ) cj hjn
    (fun z hz => h0_x0S (Bd PB xsF) xsF ysF cRF y0 z (hb0 z hz))

end Found.Pnp3096

#print axioms Found.Pnp3096.cf_loopZ
