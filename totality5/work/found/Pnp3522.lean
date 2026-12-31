/-
  T330 piece 3522. found/Pnp3522 -- chain 3, step c5d-13m: the msOf loop bound from three final bounds.
  vb_msOfN (Pnp3516) needs the numeric conditions NumX at every step j below the layer count; numX_all (Pnp3520) gives
  them from D, N >= 1, the head bounds >= 1 (HdOk), the final D_J <= M, 16 N_J + 4 <= M and the moduli bound. So the
  msOf term is value bounded under these (vb_msOfF).
    * vb_msOfF.
  CIC dependence: none.
-/
import found.Pnp3516
import found.Pnp3520
namespace Found.Pnp3522
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy msOfT)
open Found.Pnp3512 (msSt)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)

/-- **the msOf loop is value bounded from three final bounds.** -/
theorem vb_msOfF {G : List Ty} (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V)
    (h3M : 3 <= M) (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (hlen : 6 * (den Gt r).length + 2 <= V)
    (hcode : forall j, Nat.le j (den Gt r).length -> (cV (vc msTy (msSt Gt Bt Dt Nt r j))).length <= V)
    (hdg : (cV (vc glTy (hdL []))).length <= V)
    (pD : Nat.le 1 (den Dt r)) (pN : Nat.le 1 (den Nt r))
    (hH : HdOk (den Bt r) (den Dt r) (den Nt r) (den Gt r).length)
    (hDJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : 16 * (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2 + 4 <= M)
    (hQ : forall j, j < (den Gt r).length -> LibAccEvalI.sqNat (Nat.succ (hdL (tlN j (den Gt r))).2.1)
      (LibAccDepth2.depth2 (dnS (den Bt r) (den Dt r) (den Nt r) j).2.2) <= M) :
    VB V (msOfT Gt Bt Dt Nt) r :=
  Found.Pnp3516.vb_msOfN M V h3 h8 hS h3M Gt Bt Dt Nt r hG hB hD hN hlen hcode hdg
    (Found.Pnp3520.numX_all M (den Gt r) (den Bt r) (den Dt r) (den Nt r) (den Gt r).length pD pN hH hDJ hNJ hQ)

end Found.Pnp3522

#print axioms Found.Pnp3522.vb_msOfF
