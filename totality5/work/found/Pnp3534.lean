/-
  T330 piece 3534. found/Pnp3534 -- chain 3, step c5d-13v: the msOf loop bound without the code hypothesis.
  The modulus appended at state i is qOf (msSt i), which by msSt_fields (Pnp3514) is the modulus that hQ_of (Pnp3523)
  bounds (q_eq). So under the hypotheses of vb_msOfP every appended modulus is at most M, N_J <= M follows from
  16 N_J + 4 <= M, and hcode_of (Pnp3533) supplies hcode once the explicit number HC is at most V (vb_msOfH).
    * q_eq, le_16, vb_msOfH.
  CIC dependence: none.
-/
import found.Pnp3533
import found.Pnp3525
namespace Found.Pnp3534
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy msOfT)
open Found.Pnp3512 (msSt)
open Found.Pnp3514 (tlN dnS msSt_fields)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)
open Found.Pnp3531 (qOf)
open Found.Pnp3533 (HC hcode_of)
variable {G : List Ty}

theorem q_eq (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G) (i : Nat) :
    qOf (msSt Gt Bt Dt Nt r i) =
      LibAccEvalI.sqNat (Nat.succ (hdL (tlN i (den Gt r))).2.1) (LibAccDepth2.depth2 (dnS (den Bt r) (den Dt r) (den Nt r) i).2.2) := by
  obtain ⟨f1, _, _, f4⟩ := msSt_fields Gt Bt Dt Nt r i
  unfold qOf
  rw [f1, f4]
  rfl

theorem le_16 (N M : Nat) (h : 16 * N + 4 <= M) : N <= M :=
  Nat.le_trans (Nat.le_trans (Found.Pnp3339.le_mul_l N 16 (Nat.le_add_left 1 15)) (Nat.le_add_right _ 4)) h

/-- **the msOf loop is value bounded, with the code hypothesis discharged.** -/
theorem vb_msOfH (M V P : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (hlen : 6 * (den Gt r).length + 2 <= V)
    (hHC : HC (cV (vc (.list glTy) (den Gt r))).length (cV (vc (.list (.prod .nat .nat)) (den Bt r))).length M
      (den Gt r).length <= V)
    (hdg : (cV (vc glTy (hdL []))).length <= V)
    (pD : Nat.le 1 (den Dt r)) (pN : Nat.le 1 (den Nt r))
    (hH : HdOk (den Bt r) (den Dt r) (den Nt r) (den Gt r).length)
    (hK : forall j, j < (den Gt r).length -> Nat.succ (hdL (tlN j (den Gt r))).2.1 <= P)
    (hDJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : 16 * (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2 + 4 <= M)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2) <= M) :
    VB V (msOfT Gt Bt Dt Nt) r :=
  have hq : forall i, i < (den Gt r).length -> qOf (msSt Gt Bt Dt Nt r i) <= M := fun i hi => by
    rw [q_eq]
    exact Found.Pnp3523.hQ_of M P (den Gt r) (den Bt r) (den Dt r) (den Nt r) (den Gt r).length hH hK hP i hi
  have hcode := fun j hj => Nat.le_trans (hcode_of Gt Bt Dt Nt r M hH hDJ (le_16 _ M hNJ) hq j hj) hHC
  Found.Pnp3525.vb_msOfP M V P h3 h8 hS h3M Gt Bt Dt Nt r hG hB hD hN hlen hcode hdg pD pN hH hK hDJ hNJ hP

end Found.Pnp3534

#print axioms Found.Pnp3534.q_eq
#print axioms Found.Pnp3534.le_16
#print axioms Found.Pnp3534.vb_msOfH
