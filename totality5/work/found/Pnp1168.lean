/-
  T330 piece 1168. found/Pnp1168 -- the diagonal simulator runs within a linear number of steps,
  with no hypotheses on the register bounds (route (a)-2, PNP_MAP note 91 (c): Pnp1166 diag_lin with
  S0 = S0of P and cb = cbOf P w K S0 of Pnp1167; for a fixed simulated program (header w K a (c' + 1),
  body P') there are alpha and beta such that on every input whose string 0 is the code of the
  program, whose string 3 is a log and whose reads agree with the simulated strings, the run ends
  within alpha |x| + beta steps with output bit false exactly when the log is a valid rejecting
  computation that passes the register check).

  diag_lin2.
    * diag_lin2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1166
import found.Pnp1167

namespace Found.Pnp1168

set_option autoImplicit false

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

open Found.Pnp1164 (diag_runP)
open Found.Pnp1165 (LinB lin_aff lin_const lin_add lin_smul lin_le)
open Found.Pnp1037 (cF)
open Found.Pnp1124 (sB)
open Found.Pnp1143 (cP)
open Found.Pnp1148 (cOk)
open Found.Pnp1072 (qK)

theorem diag_lin2 (w K a c' : Nat) (P' : List IIns) (P : List IIns) (hP : P = .rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P') :
    Exists fun al : Nat => Exists fun be : Nat =>
    forall (xs : List (List Bool)) (s : List Bool) (_hs : nthS xs 3 = some s) (sP : List Bool)
    (_hk2 : nthS xs 0 = some (encP P sP)) (_hPw : P.length <= w)
    (xsim : List (List Bool)) (_hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins),
    (((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> Exists fun N => Exists fun y =>
      N <= al * (encP P sP).length + be /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = false) /\
    ((((((FmtC xs 3 w ((c' + a * (encP P sP).length) + 1) s /\ forall u, u < (c' + a * (encP P sP).length) + 1 -> InP (decL w s) P w u) /\ (decL w s (c' + a * (encP P sP).length)).pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w ((c' + a * (encP P sP).length) + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r ((c' + a * (encP P sP).length) + 1)).2 = true) -> False) -> Exists fun N => Exists fun y =>
      N <= al * (encP P sP).length + be /\ IRuns xs uq N 0 emp 2139 y /\ Found.Owf4.outBit (y 16) = true)   := by
  obtain ⟨al, be, hb⟩ := Found.Pnp1166.diag_lin w K a c' (Found.Pnp1167.cbOf P w K (Found.Pnp1167.S0of P)) P' P hP
  exact ⟨al, be, fun xs s hs sP hk2 hPw xsim hRd => hb xs s hs sP hk2 hPw xsim hRd (Found.Pnp1167.S0of P)
    (Found.Pnp1167.hE_of xs P sP hk2) (Found.Pnp1167.hcbK_of xs P sP hk2 w K _ s _)⟩

end Found.Pnp1168

#print axioms Found.Pnp1168.diag_lin2
