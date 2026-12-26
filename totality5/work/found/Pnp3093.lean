/-
  T330 piece 3093. found/Pnp3093 -- H67 route (i), MagU piece MU3c-21c: the round loop with all state sizes proved.
  The size hypotheses of cf_loopB (Pnp3083) are now theorems with explicit parameters: candidate count and answer
  length bounded by the state length (QK = QM = x, from xs_le_st and ys_le_st of Pnp3092), the width
  QW = QWof x x QP + (12x + 6 + QP) (Pnp3091), the environment bound QE = envPE x x x QP (Pnp3090, Pnp3092), and the
  state length bound B = stPE (Pnp3087). So the whole round loop is one program (cf_loopP) under: the domain
  hypothesis hR, a nonempty candidate list, candidate points in PB with code length at most PF z and PF z below a
  polynomial in the state length, and polynomial bounds in |z| on the seed and candidate counts and lengths.
    * QWP, cf_loopP.
  CIC dependence: none.
-/
import found.Pnp3092
namespace Found.Pnp3093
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
open Found.Pnp3056 (ansC)
open Found.Pnp3060 (inner candP)
open Found.Pnp3067 (stepR)
open Found.Pnp3080 (InvL)
open Found.Pnp3081 (Fr)
open Found.Pnp3083 (Bd cf_loopB)
open Found.Pnp3087 (stPE hL_poly)
open Found.Pnp3088 (hK_inv hp_inv)
open Found.Pnp3089 (hy_inv)
open Found.Pnp3090 (hE_inv)
open Found.Pnp3091 (QWof hW_QW h8_QW hM_QW)
open Found.Pnp3092 (xs_le_st ys_le_st envPE envB_mono lin)

variable {T : Ty}

/-- the width parameter of the loop. -/
def QWP (QP : PE) : PE := .add (QWof .x .x QP) (.add (.add (.mul (.c 12) .x) (.c 6)) QP)

/-- **the whole round loop with all state sizes proved.** -/
theorem cf_loopP (R : List Bool -> Prop) (qf Pt : List Bool -> List Bool) (pt : List Bool -> Ty.D T)
    (hPt : forall y, Pt y = cV (vc T (pt y))) (D Cc : List Bool -> Prop) (Bh : PE)
    (cA : CompF D (ansC qf)) (cPt : CompF (fun _ => True) Pt)
    (hd0 : forall c, Cc c -> D (inner (enc c (enc [] []))))
    (PB : List Bool -> Ty.D T -> Prop) (xsF ysF : List Bool -> List (List Bool)) (cRF : List Bool -> List Bool)
    (hne : forall z, R z -> ysF z ≠ [])
    (hpb : forall z, R z -> forall y, List.Mem y (ysF z) -> PB z (pt y))
    (PF LF KF : List Bool -> Nat) (QP Qx Qy QL QK Qp Qc : PE)
    (hPF : forall z, R z -> forall q, PB z q -> (cV (vc T q)).length <= PF z)
    (hPQ : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> PF z <= pe QP s.length)
    (hx : forall z, R z -> forall x, List.Mem x (xsF z) -> x.length <= LF z)
    (hy : forall z, R z -> forall y, List.Mem y (ysF z) -> y.length <= KF z)
    (b1 : forall z, R z -> (xsF z).length <= pe Qx z.length) (b2 : forall z, R z -> (ysF z).length <= pe Qy z.length)
    (b4 : forall z, R z -> LF z <= pe QL z.length) (b5 : forall z, R z -> KF z <= pe QK z.length)
    (b6 : forall z, R z -> PF z <= pe Qp z.length) (b7 : forall z, R z -> (cRF z).length <= pe Qc z.length)
    (hR : forall z, R z -> forall s, InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) s -> RM (fun w => D (inner w)) Cc (candP qf Pt) Bh s)
    (x0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cx : CompF R x0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z))
    (h0 : forall z, R z -> InvL (Bd PB xsF z) (xsF z) (ysF z) (cRF z) (x0 z)) :
    CompF R (fun z => iterL (stepR (Fr qf pt)) (jl z) (x0 z)) :=
  cf_loopB R qf Pt pt hPt D Cc Bh cA cPt hd0 PB xsF ysF cRF hne hpb
    (QWP QP) .x (envPE .x .x .x QP) .x QP (stPE Qx Qy Qx QL QK Qp Qc)
    hR
    (fun z _ s h => hK_inv qf pt _ (xsF z) (ysF z) (cRF z) s h s.length (ys_le_st _ _ _ _ s h))
    (fun z hz s h => hp_inv qf pt _ (xsF z) (ysF z) (cRF z) s h s.length (pe QP s.length) (xs_le_st _ _ _ _ s h)
      (fun y hy' => Nat.le_trans (hPF z hz (pt y) (hpb z hz y hy')) (hPQ z hz s h)))
    (fun _ _ s _ => Nat.le_trans (hW_QW .x .x QP s.length) (Nat.le_add_right _ _))
    (fun z hz s h =>
      have hh := hy_inv (xsF z).length (PF z) (PB z) (hPF z hz) (xsF z) (ysF z) (cRF z) s h
      And.intro (Nat.le_trans hh.1 (Nat.le_trans (Nat.add_le_add (lin 12 6 (xs_le_st _ _ _ _ s h)) (hPQ z hz s h))
        (Nat.le_add_left _ _))) (Nat.le_trans hh.2 (xs_le_st _ _ _ _ s h)))
    (fun _ _ s _ => Nat.le_trans (h8_QW .x .x QP s.length) (Nat.le_add_right _ _))
    (fun _ _ s _ => Nat.le_trans (hM_QW .x .x QP s.length) (Nat.le_add_right _ _))
    (fun z hz s h => Nat.le_trans
      (hE_inv qf pt (xsF z).length s.length s.length (pe QP s.length) (PB z)
        (fun q hq => Nat.le_trans (hPF z hz q hq) (hPQ z hz s h)) (xsF z) (ysF z) (cRF z) s h
        (xs_le_st _ _ _ _ s h) (ys_le_st _ _ _ _ s h)
        (fun y hy' => Nat.le_trans (hPF z hz (pt y) (hpb z hz y hy')) (hPQ z hz s h)))
      (envB_mono _ _ _ _ _ _ _ _ (xs_le_st _ _ _ _ s h) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)))
    (fun z hz s h => hL_poly PB xsF ysF cRF (fun z => (xsF z).length) LF KF PF Qx Qy Qx QL QK Qp Qc z
      (hPF z hz) (hx z hz) (hy z hz) (b1 z hz) (b2 z hz) (b1 z hz) (b4 z hz) (b5 z hz) (b6 z hz) (b7 z hz) s h)
    x0 jf jl cx cj hjn h0

end Found.Pnp3093

#print axioms Found.Pnp3093.cf_loopP
