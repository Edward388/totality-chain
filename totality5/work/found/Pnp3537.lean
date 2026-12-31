/-
  T330 piece 3537. found/Pnp3537 -- chain 3, step c5d-13y: the msOf loop bound from one size parameter X.
  If the codes of the input layer list and bound list, the moduli bound M and the number of layers are all at most
  X >= 1, then HC <= 64 X^2 (hc_le, Pnp3535), 6|Gt| + 2 <= 3X (hlen_of, Pnp3536) and the default layer has code 20
  (hdg_le). So vb_msOfH (Pnp3534) holds as soon as 64 X^2 <= V and 20 <= V (vb_msOfX).
    * vb_msOfX.
  CIC dependence: none.
-/
import found.Pnp3534
import found.Pnp3535
import found.Pnp3536
namespace Found.Pnp3537
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy msOfT)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL)
open Found.Pnp3518 (HdOk)
variable {G : List Ty}

/-- **the msOf loop is value bounded once 64 X^2 <= V.** -/
theorem vb_msOfX (M V P X : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V)
    (hS : Found.Pnp3486.stc M <= V) (h3M : 3 <= M)
    (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (h1 : 1 <= X) (xG : (cV (vc (.list glTy) (den Gt r))).length <= X)
    (xB : (cV (vc (.list (.prod .nat .nat)) (den Bt r))).length <= X) (xM : M <= X) (xJ : (den Gt r).length <= X)
    (hX : 64 * (X * X) <= V) (h20 : 20 <= V)
    (pD : Nat.le 1 (den Dt r)) (pN : Nat.le 1 (den Nt r))
    (hH : HdOk (den Bt r) (den Dt r) (den Nt r) (den Gt r).length)
    (hK : forall j, j < (den Gt r).length -> Nat.succ (hdL (tlN j (den Gt r))).2.1 <= P)
    (hDJ : (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.1 <= M)
    (hNJ : 16 * (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2 + 4 <= M)
    (hP : LibAccEvalI.sqNat P (LibAccDepth2.depth2 (dnS (den Bt r) (den Dt r) (den Nt r) (den Gt r).length).2.2) <= M) :
    VB V (msOfT Gt Bt Dt Nt) r :=
  have x1 : X <= X * X := Found.Pnp3339.le_mul_l X X h1
  have x3 : 3 * X <= 64 * (X * X) :=
    Nat.le_trans (Nat.mul_le_mul_left 3 x1) (Nat.mul_le_mul_right _ (Nat.le_add_left 3 61))
  have hlen : 6 * (den Gt r).length + 2 <= V :=
    Nat.le_trans (Found.Pnp3536.hlen_of glTy (den Gt r)) (Nat.le_trans (Nat.mul_le_mul_left 3 xG) (Nat.le_trans x3 hX))
  Found.Pnp3534.vb_msOfH M V P h3 h8 hS h3M Gt Bt Dt Nt r hG hB hD hN hlen
    (Nat.le_trans (Found.Pnp3535.hc_le _ _ M _ X h1 xG xB xM xJ) hX)
    (Found.Pnp3536.hdg_le V h20) pD pN hH hK hDJ hNJ hP

end Found.Pnp3537

#print axioms Found.Pnp3537.vb_msOfX
