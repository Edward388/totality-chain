/-
  T330 piece 1138. found/Pnp1138 -- the universal check with the linear register-pass bound
  (route (a)-2, PNP_MAP note 91 (iv): Pnp1095 with the register stage of Pnp1137 wrapped as a
  StageSpecB (rspecP, as Pnp1094 rspecL); the record bound cb only has to cover
  cCoreP + 15 (S0 + w + 1 + cRest + 1), with no counter length J2; the step bound is univB).

  rspecP, univ_specP.
    * rspecP, univ_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1095
import found.Pnp1137

namespace Found.Pnp1138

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

open Found.Pnp1095 (rgB univB)
open Found.Pnp1132 (cRest cCoreP)
open Found.Pnp786 (Ev)
open Found.Pnp825 (Eff)
open Found.Pnp931 (PcOk)
open Found.Pnp799 (IRuns)

section
variable (xs xsim : List (List Bool)) (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
  (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
  (h : RegStageAt q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
    yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
  (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T K : Nat)
  (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T)
  (S0 cb Sx : Nat)
  (hE : forall p1 ins p2 sP, nthS xs kP = some (encP (p1 ++ ins :: p2) sP) -> Found.Pnp1025.eF ins <= S0)
  (hSx : T * (cb + 2) + 1 + T <= Sx)
  (hcbK : forall t, t < K -> forall t' p1 ins p2 sP m, t' < T -> nthS xs kP = some (encP (p1 ++ ins :: p2) sP) ->
      (lg t').pc = p1.length -> w = (lg t').pc + m ->
      cCoreP S0 m (lg t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)

include h hkL hP hE hSx hcbK in
theorem rspecP :
    StageSpecB xs q o2 o3 bad (fun x => UPreL S0 w T Sx 0 x /\ x 25 = trs K) (UPreL S0 w T Sx K)
      (forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) (K * (cR T cb Sx + 2) + 1) :=
  ⟨fun x hx hc => Found.Pnp1137.rstage_accP xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP S0 cb Sx hE hSx hcbK x hx.1 hx.2 hc,
   fun x hx hn => Found.Pnp1137.rstage_rejP xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP S0 cb Sx hE hSx hcbK x hx.1 hx.2
     (Found.Pnp976.some_false (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hn)⟩

end

theorem univ_specP (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Dc k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hLa : LastAt q Dc k H Acc Bad Dl) (hD : DupAt q Acc 19 18 1) (h0 : Pc0At q (Acc + 7) k (Acc + 8) Bad)
    (Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (hL : LoopAt q (Acc + 8) 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes Bad E1
      k2 9 10 11 12 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X2
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hx0 : StartOk w (T' + 1) x0)
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : (T' + 1) * (w + 2) <= Pf)
    (J : Nat) (hTJ : (T' + 1) * (w + 2) <= pow2 J) (hC : (encP P sP).length < pow2 J) (hj0 : (x0 35).length <= rS P w J)
    (h9 : (x0 9).length <= jK P)
    (hRG : RGlueAt q Done) (o3 K : Nat) (hK : x0 40 = trs K)
    (xsim : List (List Bool)) (ku0 ku1 ku2 kuN : Nat) (oR fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR A'R B'R Pd'R Pp'R Pj'R Pr'R PdFR PdTR okR yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR : Nat)
    (hReg : RegStageAt q (Done + 9) o3 oR k k2 fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR A'R B'R Pd'R Pp'R
      Pj'R Pr'R PdFR PdTR okR Bad yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR ku0 ku1 ku2 kuN dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR)
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim ku0 ku1 ku2 kuN ins)
    (M S0 cb Sx : Nat)
    (hE : forall p1 ins p2 sP', nthS xs k2 = some (encP (p1 ++ ins :: p2) sP') -> Found.Pnp1025.eF ins <= S0)
    (hSx : (T' + 1) * (cb + 2) + 1 + (T' + 1) <= Sx)
    (hcbK : forall t, t < K -> forall t' p1 ins p2 sP' m, t' < T' + 1 -> nthS xs k2 = some (encP (p1 ++ ins :: p2) sP') ->
      (decL w s t').pc = p1.length -> w = (decL w s t').pc + m ->
      cCoreP S0 m (decL w s t').pc p1 ins t + 15 * (S0 + w + 1 + cRest S0 p1 ins t + 1) <= cb)
    (hM0 : M + fullB P T' w cf J M + rgB M (fullB P T' w cf J M) K <= S0)
    (hMx : M + fullB P T' w cf J M + rgB M (fullB P T' w cf J M) K <= Sx) :
    StageSpecB xs q o o3 Bad
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M)
      (UPreL S0 w (T' + 1) Sx K)
      ((((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true)
      (univB P T' w cf J M K cb Sx) := by
  have S1 := Found.Pnp1094.stage_lenB xs q o Done Bad _ _ _ _
    (Found.Pnp1088.full_pc_specB xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD h0
      Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT
      X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 hL w T' s hs P sP hk2 hPw x0 hx0 Pf cf hIf hTf J hTJ hC hj0 h9 M) M
  have S1' := Found.Pnp1094.stage_mapB xs q o Done Bad _ _
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M) _ _ _ _ _ S1
      (fun x hx => ⟨⟨hx.1, hx.2 30, hx.2 33, hx.2 34⟩, hx.2⟩) (fun _ p => p) (fun c => c) (fun c => c) (Nat.le_refl _)
  have S2 := Found.Pnp1094.stage_lenB xs q Done (Done + 9) Bad _ _ _ _
    (Found.Pnp1011.rglue_specB xs q Done Bad w (T' + 1) K (M + fullB P T' w cf J M) hRG x0 hK) (M + fullB P T' w cf J M)
  have S2' := Found.Pnp1094.stage_mapB xs q Done (Done + 9) Bad _ _
      (fun x => (UPre w (T' + 1) 0 x /\ forall r, 35 < r -> x r = x0 r) /\ forall r, (x r).length <= M + fullB P T' w cf J M)
      _ _ _ _ _ S2 (fun x hx => ⟨⟨hx.1, hx.2 25, hx.2 17⟩, hx.2⟩) (fun _ p => p) (fun c => c) (fun c => c) (Nat.le_refl _)
  refine Found.Pnp1094.stage_mapB xs q o o3 Bad _ _ _ _ _ _ _ _
    (Found.Pnp1011.stage_seqDB xs q o Done o3 Bad _ _ _ _
      (True /\ forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true) _ _ S1' (fun c1 => ?_) (Found.Pnp996.cpc_dec xs k w T' H s hs P))
    (fun _ p => p) (fun _ p => p) (fun c => ⟨c.1, True.intro, c.2⟩) (fun c => ⟨c.1, c.2.2⟩) (Nat.le_refl _)
  have S3 := rspecP xs xsim q (Done + 9) o3 oR k k2 fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR
    A'R B'R Pd'R Pp'R Pj'R Pr'R PdFR PdTR okR Bad yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR ku0 ku1 ku2 kuN dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR hReg
    w (decL w s) (efP P (decL w s)) (T' + 1) K (Found.Pnp1000.hkL xs k w (T' + 1) s hs c1.1.1.1)
    (Found.Pnp1000.pcok xs xsim k2 ku0 ku1 ku2 kuN w s P sP hk2 (T' + 1) hRd c1.1.1.2) S0 cb Sx hE hSx hcbK
  have S3' := Found.Pnp1094.stage_mapB xs q (Done + 9) o3 Bad _ _
      (fun y => (UPre w (T' + 1) 0 y /\ y 25 = trs K) /\
        forall r, (y r).length <= M + fullB P T' w cf J M + rgB M (fullB P T' w cf J M) K) _ _ _ _ _ S3
      (fun x hx => ⟨⟨hx.1.1, fun m _ => Nat.le_trans (hx.2 _) hM0, Nat.le_trans (hx.2 6) hMx,
        Nat.le_trans (hx.2 17) hMx, Nat.le_trans (hx.2 18) hMx⟩, hx.1.2⟩)
      (fun _ p => p) (fun c => c) (fun c => c) (Nat.le_refl _)
  exact Found.Pnp1011.stage_seqB xs q Done (Done + 9) o3 Bad _ _ _ _ _ _ _ S2' S3' (Or.inl True.intro)

end Found.Pnp1138

#print axioms Found.Pnp1138.rspecP
#print axioms Found.Pnp1138.univ_specP
