/-
  T330 piece 1122. found/Pnp1122 -- the universal check of the concrete program within a step bound
  (route (a)-2, PNP_MAP note 90, the diagonal copy: univ_specB of Pnp1095 for the program uq of
  Pnp1121 (reject pc H = 2, log at string 3, program at string 0, simulated strings 0, 1, 2 read
  through string 0, 1, 2 and any other index through the missing string 5); every position a number
  and every layout hypothesis discharged by Pnp1121; what is left are the facts about the input
  strings, the start registers and the size parameters).

  uq_univ.
    * uq_univ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1121

namespace Found.Pnp1122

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
open Found.Pnp1121 (uq uq_F uq_G uq_R uq_La uq_D uq_0 uq_L uq_RG uq_Reg)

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
    StageSpecB xs uq 1800 1896 1895
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M)
      (UPreL S0 w (T' + 1) Sx K)
      ((((FmtC xs 3 w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = 2) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true)
      (univB P T' w cf J M K cb Sx)  :=
  Found.Pnp1095.univ_specB xs uq 1800 212 3 1895 319 0 136 268 1621 0 81 631 891 530 1119 1596 121 2 40 199 uq_F uq_G uq_R uq_La uq_D uq_0 213 1895 1653 356 303 1605 1699 1704 1624 1893 285 269 1622 24 105 827 967 581 1410 8 89 390 663 555 1212 406 468 1630 1716 1740 1764 1724 1748 1772 1708 1732 1756 372 381 302 uq_L w T' s hs P sP hk2 hPw x0 hx0 Pf cf hIf hTf J hTJ hC hj0 h9 uq_RG 1896 K hK xsim 0 1 2 5 233 1895 1668 364 311 1613 1701 1706 1636 277 1623 32 113 859 1043 606 1503 16 97 398 739 580 1305 431 493 1852 1869 1780 1887 1795 1875 1785 1703 1894 1868 1880 1790 1695 1696 1697 1698 1691 1683 1687 1692 1684 1688 1693 1685 1689 1694 1686 1690 266 uq_Reg hRd M S0 cb Sx J2 hE hJ2 hSx hcbK hM0 hMx

end Found.Pnp1122

#print axioms Found.Pnp1122.uq_univ
