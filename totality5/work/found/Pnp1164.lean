/-
  T330 piece 1164. found/Pnp1164 -- the diagonal simulator program runs to the end within a linear
  step bound (route (a)-2, PNP_MAP note 91 (c): Pnp1127 diag_run for the program uq of Pnp1162 with
  the universal check of Pnp1163; register 35 starts empty after the setup stage, so its bound Lj is
  0; there is no log length bound J and no hypothesis S0 >= M + fullB + rgB; the step bound is
  1 + M + univP + (M + univP + 3) with univP linear (Pnp1160)).

  diag_runP.
    * diag_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1163

namespace Found.Pnp1164

open Found.Pnp774 (IIns binV)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk)
open Found.Pnp988 (Pc0At inp_lt)
open Found.Pnp991 (LastAt)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1048 (rS)
open Found.Pnp1072 (jK qK)
open Found.Pnp1084 (fB)
open Found.Pnp779 (lead)
open Found.Pnp9 (pow2)

open Found.Pnp1088 (fullB)
open Found.Pnp1092 (UPreL)
open Found.Pnp1034 (cR)
open Found.Pnp1028 (cCore)
open Found.Pnp997 (RGlueAt)
open Found.Pnp934 (RegStageAt)
open Found.Pnp925 (RdAgree)
open Found.Pnp828 (passE)
open Found.Pnp1000 (efP)

open Found.Pnp1088 (fullB)
open Found.Pnp1092 (UPreL)
open Found.Pnp1028 (cCore)
open Found.Pnp925 (RdAgree)
open Found.Pnp828 (passE)
open Found.Pnp1000 (efP)
open Found.Pnp1095 (rgB)
open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp1162 (uq uq_S)
open Found.Pnp1124 (sB sim_gen)
open Found.Pnp778 (emp)
open Found.Pnp799 (IRuns)

theorem diag_runP (xs : List (List Bool))
    (w : Nat)
    (K : Nat)
    (s : List Bool)
    (hs : nthS xs 3 = some s)
    (P : List IIns)
    (sP : List Bool)
    (hk2 : nthS xs 0 = some (encP P sP))
    (hPw : P.length <= w)
    (a c' : Nat)
    (P' : List IIns)
    (hP : P = .rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P')
    (Pf cf : Nat)
    (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf)
    (hTf : ((c' + a * (encP P sP).length) + 1) * (w + 2) <= Pf)
    (xsim : List (List Bool))
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (M S0 cb Sx : Nat)
    (hM : sB w K a (c' + 1) (encP P sP).length <= M)
    (hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hSx : ((c' + a * (encP P sP).length) + 1) * (cb + 2) + 1 + ((c' + a * (encP P sP).length) + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < (c' + a * (encP P sP).length) + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
    (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hMx : M + fullP P (c' + a * (encP P sP).length) w cf M 0 + rgB M (fullP P (c' + a * (encP P sP).length) w cf M 0) K <= Sx) :
    (((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> Exists fun N => Exists fun y =>
      N <= 1 + M + (univP P (c' + a * (encP P sP).length) w cf 0 M K cb Sx) + (M + (univP P (c' + a * (encP P sP).length) w cf 0 M K cb Sx) + 3) /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> False) -> Exists fun N => Exists fun y =>
      N <= 1 + M + (univP P (c' + a * (encP P sP).length) w cf 0 M K cb Sx) + (M + (univP P (c' + a * (encP P sP).length) w cf 0 M K cb Sx) + 3) /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = true) := by
  subst hP
  exact sim_gen xs uq 0 1808 2042 122 2094 2139 uq_S w K a c' P' sP hk2 _ _ _ M hM
    (fun x0 hx0 h35 h9 hK => Found.Pnp1163.uq_univP xs w _ s hs _ sP hk2 hPw x0 hx0 Pf cf hIf hTf 0
      (by rw [h35]; exact Nat.zero_le _) (by rw [h9]; exact Nat.zero_le _) K hK xsim hRd M S0 cb Sx hE hSx
      hcbK hMx)

end Found.Pnp1164

#print axioms Found.Pnp1164.diag_runP
