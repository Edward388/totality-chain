/-
  T330 piece 1127. found/Pnp1127 -- the diagonal simulator program runs to the end (route (a)-2,
  PNP_MAP note 90: for the program uq of Pnp1125, started at 0 with empty registers on strings whose
  string 0 is the code of a normal-form program with header w K a (c' + 1), whose string 3 is a
  log s, and with the size parameters of Pnp1126 at T' = c' + a * |x|, the run reaches the exit 2135
  with output bit false when the log is a valid rejecting computation that passes the register
  check (the condition C of Pnp1126) and with output bit true otherwise; Pnp1124 sim_gen with
  Pnp1126 uq_univ and Pnp1125 uq_S).

  diag_run.
    * diag_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1126
import found.Pnp1124

namespace Found.Pnp1127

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
open Found.Pnp1095 (rgB univB)
open Found.Pnp1125 (uq uq_S)
open Found.Pnp1124 (sB sim_gen)
open Found.Pnp778 (emp)
open Found.Pnp799 (IRuns)

theorem diag_run (xs : List (List Bool))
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
    (J : Nat)
    (hTJ : ((c' + a * (encP P sP).length) + 1) * (w + 2) <= pow2 J)
    (hC : (encP P sP).length < pow2 J)
    (xsim : List (List Bool))
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (M S0 cb Sx J2 : Nat)
    (hM : sB w K a (c' + 1) (encP P sP).length <= M)
    (hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hJ2 : ((c' + a * (encP P sP).length) + 1) * (w + 2) < pow2 J2)
    (hSx : ((c' + a * (encP P sP).length) + 1) * (cb + 2) + 1 + ((c' + a * (encP P sP).length) + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < (c' + a * (encP P sP).length) + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
    (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCore S0 m (decL w s t').pc J2 p1 ins t + 15 * (S0 + cCore S0 m (decL w s t').pc J2 p1 ins t + 1) <= cb)
    (hM0 : M + fullB P (c' + a * (encP P sP).length) w cf J M + rgB M (fullB P (c' + a * (encP P sP).length) w cf J M) K <= S0)
    (hMx : M + fullB P (c' + a * (encP P sP).length) w cf J M + rgB M (fullB P (c' + a * (encP P sP).length) w cf J M) K <= Sx) :
    (((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> Exists fun N => Exists fun y =>
      N <= 1 + M + (univB P (c' + a * (encP P sP).length) w cf J M K cb Sx) + (M + (univB P (c' + a * (encP P sP).length) w cf J M K cb Sx) + 3) /\ IRuns xs uq N 0 emp 2135 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> False) -> Exists fun N => Exists fun y =>
      N <= 1 + M + (univB P (c' + a * (encP P sP).length) w cf J M K cb Sx) + (M + (univB P (c' + a * (encP P sP).length) w cf J M K cb Sx) + 3) /\ IRuns xs uq N 0 emp 2135 y /\ Found.Owf4.outBit (y 16) = true) := by
  subst hP
  exact sim_gen xs uq 0 1804 2038 122 2090 2135 uq_S w K a c' P' sP hk2 _ _ _ M hM
    (fun x0 hx0 h35 h9 hK => Found.Pnp1126.uq_univ xs w _ s hs _ sP hk2 hPw x0 hx0 Pf cf hIf hTf J hTJ hC
      (by rw [h35]; exact Nat.zero_le _) (by rw [h9]; exact Nat.zero_le _) K hK xsim hRd M S0 cb Sx J2 hE hJ2 hSx
      hcbK hM0 hMx)

end Found.Pnp1127

#print axioms Found.Pnp1127.diag_run
