/-
  T330 piece 1126. found/Pnp1126 -- the universal check of the concrete program within a step bound
  (route (a)-2, PNP_MAP note 90, the diagonal simulator: univ_specB of Pnp1095 for the program uq of
  Pnp1125 (reject pc H = 2, log at string 3, program at string 0, simulated strings 0, 1, 2 read
  through string 0, 1, 2 and any other index through the missing string 5); every position a number
  and every layout hypothesis discharged by Pnp1125; what is left are the facts about the input
  strings, the start registers and the size parameters).

  uq_univ.
    * uq_univ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1125

namespace Found.Pnp1126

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
open Found.Pnp1125 (uq uq_F uq_G uq_R uq_La uq_D uq_0 uq_L uq_RG uq_Reg)

theorem uq_univ (xs : List (List Bool))
    (w T' : Nat)
    (s : List Bool)
    (hs : nthS xs 3 = some s)
    (P : List IIns)
    (sP : List Bool)
    (hk2 : nthS xs 0 = some (encP P sP))
    (hPw : P.length <= w)
    (x0 : Nat -> List Bool)
    (hx0 : StartOk w (T' + 1) x0)
    (Pf cf : Nat)
    (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf)
    (hTf : (T' + 1) * (w + 2) <= Pf)
    (J : Nat)
    (hTJ : (T' + 1) * (w + 2) <= pow2 J)
    (hC : (encP P sP).length < pow2 J)
    (hj0 : (x0 35).length <= rS P w J)
    (h9 : (x0 9).length <= jK P)
    (K : Nat)
    (hK : x0 40 = trs K)
    (xsim : List (List Bool))
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (M S0 cb Sx J2 : Nat)
    (hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hJ2 : (T' + 1) * (w + 2) < pow2 J2)
    (hSx : (T' + 1) * (cb + 2) + 1 + (T' + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < T' + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
      (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCore S0 m (decL w s t').pc J2 p1 ins t + 15 * (S0 + cCore S0 m (decL w s t').pc J2 p1 ins t + 1) <= cb)
    (hM0 : M + fullB P T' w cf J M + rgB M (fullB P T' w cf J M) K <= S0)
    (hMx : M + fullB P T' w cf J M + rgB M (fullB P T' w cf J M) K <= Sx) :
    StageSpecB xs uq 2038 2090 122
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M)
      (UPreL S0 w (T' + 1) Sx K)
      ((((FmtC xs 3 w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true)
      (univB P T' w cf J M K cb Sx)  :=
  Found.Pnp1095.univ_specB xs uq 2038 216 3 122 323 0 140 272 1625 1 82 635 895 534 1123 1600 125 2 41 203 uq_F uq_G uq_R uq_La uq_D uq_0 217 2135 1657 360 307 1609 1703 1708 1628 2133 289 273 1626 25 106 831 971 585 1414 9 90 394 667 559 1216 410 472 1634 1720 1744 1768 1728 1752 1776 1712 1736 1760 376 385 306 uq_L w T' s hs P sP hk2 hPw x0 hx0 Pf cf hIf hTf J hTJ hC hj0 h9 uq_RG 2090 K hK xsim 0 1 2 5 237 2135 1672 368 315 1617 1705 1710 1640 281 1627 33 114 863 1047 610 1507 17 98 402 743 584 1309 435 497 2092 2109 1784 2127 1799 2115 1789 1707 2134 2108 2120 1794 1699 1700 1701 1702 1695 1687 1691 1696 1688 1692 1697 1689 1693 1698 1690 1694 270 uq_Reg hRd M S0 cb Sx J2 hE hJ2 hSx hcbK hM0 hMx

end Found.Pnp1126

#print axioms Found.Pnp1126.uq_univ
