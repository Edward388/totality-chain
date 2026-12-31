/-
  T330 piece 3525. found/Pnp3525 -- chain 3, step c5d-13o: the msOf loop bound from final bounds only.
  vb_msOfF (Pnp3522) with its moduli hypothesis supplied by hQ_of (Pnp3523): if D, N >= 1, every head layer has
  bounds >= 1 and k_j + 1 <= P, and the final values satisfy D_J <= M, 16 N_J + 4 <= M and sqNat P (depth2 N_J) <= M,
  then the msOf term is value bounded (vb_msOfP). All hypotheses are about the final dnS values and the layer list.
    * vb_msOfP.
  CIC dependence: none.
-/
import found.Pnp3522
import found.Pnp3523
namespace Found.Pnp3525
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

/-- **the msOf loop is value bounded from final bounds only.** -/
theorem vb_msOfP {G : List Ty} (M V P : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (hlen : 6 * (den Gt r).length + 2 <= V)
    (hcode : forall j, Nat.le j (den Gt r).length -> (cV (vc msTy (msSt Gt Bt Dt Nt r j))).length <= V)
    (hdg : (cV (vc glTy (hdL []))).length <= V)
    (pD : Nat.le 1 (den Dt r)) (pN : Nat.le 1 (den Nt r))
    (hH : HdOk (den Bt r) (den Dt r) (den Nt r) (den Gt r).length)
    (hK : forall j, j < (den Gt r).length -> Nat.succ (hdL (tlN j (den Gt r))).2.1 <= P)
    (hDJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : 16 * (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2 + 4 <= M)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2) <= M) :
    VB V (msOfT Gt Bt Dt Nt) r :=
  Found.Pnp3522.vb_msOfF M V h3 h8 hS h3M Gt Bt Dt Nt r hG hB hD hN hlen hcode hdg pD pN hH hDJ hNJ
    (Found.Pnp3523.hQ_of M P (den Gt r) (den Bt r) (den Dt r) (den Nt r) (den Gt r).length hH hK hP)

end Found.Pnp3525

#print axioms Found.Pnp3525.vb_msOfP
