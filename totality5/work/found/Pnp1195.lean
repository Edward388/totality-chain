/-
  T330 piece 1195. found/Pnp1195 -- the universal check of the simulator with the pre-check, with potential
  bounds (route (a)-2, PNP_MAP note 91 (c): univ_specP of Pnp1159 for the program uq2 of Pnp1194
  (reject pc H = 2, log at string 3, program at string 0, simulated strings through 0, 1, 2, 5);
  every position a number and every layout hypothesis discharged by Pnp1194; what is left are the
  facts about the input strings, the start registers and the size parameters, now with no log
  length bound J and with the linear step bound univP).

  uq2_univP.
    * uq2_univP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1194
import found.Pnp1126

namespace Found.Pnp1195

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
open Found.Pnp1194 (uq2 uq2_F uq2_G uq2_R uq2_La uq2_D uq2_0 uq2_L uq2_RG uq2_C4 uq2_Reg)

open Found.Pnp1158 (fullP)
open Found.Pnp1159 (univP)
open Found.Pnp1132 (cRest cCoreP)

theorem uq2_univP (xs : List (List Bool))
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
    (Lj : Nat)
    (hj0 : (x0 35).length <= Lj)
    (h9 : (x0 9).length <= jK P)
    (K : Nat)
    (hK : x0 40 = trs K)
    (xsim : List (List Bool))
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins)
    (M S0 cb Sx : Nat)
    (hE : forall p1 ins p2 sP', nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hSx : (T' + 1) * (cb + 2) + 1 + (T' + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < T' + 1 -> nthS xs 0 = some (encP (p1 ++ ins :: p2) sP') ->
      (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hMx : M + fullP P T' w cf M Lj + rgB M (fullP P T' w cf M Lj) K <= Sx) :
    StageSpecB xs uq2 1808 1860 122
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M)
      (UPreL S0 w (T' + 1) Sx K)
      ((((FmtC xs 3 w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true)
      (univP P T' w cf Lj M K cb Sx) :=
  Found.Pnp1159.univ_specP xs uq2 1808 216 3 122 327 0 140 276 1629 1 82 639 899 538 1127 1604 125 2 41 203 uq2_F uq2_G uq2_R uq2_La uq2_D uq2_0 217 2860 1661 364 311 1613 1707 1712 1632 2858 293 277 1630 25 106 835 975 589 1418 9 90 398 671 563 1220 414 476 1638 1724 1748 1772 1732 1756 1780 1716 1740 1764 380 389 310 uq2_L w T' s hs P sP hk2 hPw x0 hx0 Pf cf hIf hTf Lj hj0 h9 uq2_RG 1860 K hK xsim 0 1 2 5 241 2860 1676 372 319 1621 1709 1714 1644 285 1631 33 114 867 1051 614 1511 17 98 406 747 588 1313 439 501 1872 2834 1788 2852 1803 2840 1793 1711 2859 2833 2845 1798 1703 1704 1705 1706 1699 1691 1695 1700 1692 1696 1701 1693 1697 1702 1694 1698 274 uq2_C4 uq2_Reg hRd M S0 cb Sx hE hSx hcbK hMx

end Found.Pnp1195

#print axioms Found.Pnp1195.uq2_univP
