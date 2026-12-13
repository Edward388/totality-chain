/-
  T330 piece 1000. found/Pnp1000 -- the universal check through the register stage (route (a)-2,
  route R1: the register stage of Pnp976 put after Pnp999; under the first condition the log string
  is the encoding of its own decoding (fmt_good), and the program checks of the pc condition give
  the program facts PcOk that the register stage needs, with the effect of each record read from
  the instruction at its pc).

  efP P lg t: the effect of the instruction of P at the pc of record t. hkL: under the format
  condition the log slot holds encLog w (decL w s) T. pcok: the records in the program and the
  agreement of the input slots give PcOk. univ_spec: from the start the checker reaches o3 with
  UPre w T K when the format, pc and register conditions hold, and the bad exit otherwise.
    * efP; hkL, pcok, univ_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp999
import found.Pnp976

namespace Found.Pnp1000

open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp825 (Eff effOf)
open Found.Pnp828 (passE)
open Found.Pnp850 (DupAt)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp925 (RdAgree)
open Found.Pnp927 (cs20)
open Found.Pnp931 (PcOk)
open Found.Pnp933 (UPre)
open Found.Pnp934 (RegStageAt)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp976 (reg_spec)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk)
open Found.Pnp988 (Pc0At)
open Found.Pnp991 (LastAt)
open Found.Pnp997 (RGlueAt)

def efP (P : List IIns) (lg : Nat -> Ev) (t : Nat) : Eff := effOf (inthI P (lg t).pc)

theorem hkL (xs : List (List Bool)) (k w T : Nat) (s : List Bool) (hs : nthS xs k = some s) (hc : FmtC xs k w T s) :
    nthS xs k = some (encLog w (decL w s) T) := by
  have e : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1 hc.2
  rw [← e]
  exact hs

theorem pcok (xs xsim : List (List Bool)) (k2 ku0 ku1 ku2 kuN w : Nat) (s : List Bool) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (T : Nat) (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim ku0 ku1 ku2 kuN ins)
    (hI : forall u, u < T -> InP (decL w s) P w u) : PcOk xs xsim k2 ku0 ku1 ku2 kuN w (decL w s) (efP P (decL w s)) T := by
  intro t ht
  obtain ⟨p1, ins, p2, _, eP, epc, _, hlt⟩ := hI t ht
  refine ⟨hlt, p1, ins, p2, sP, by rw [← eP]; exact hk2, epc, ?_, hRd p1 ins p2 eP⟩
  show effOf (inthI P (decL w s t).pc) = effOf (some ins)
  rw [epc, eP, Found.Pnp969.inth_at]

theorem univ_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Dc k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hLa : LastAt q Dc k H Acc Bad Dl) (hD : DupAt q Acc 19 18 1) (h0 : Pc0At q (Acc + 7) k (Acc + 8) Bad)
    (Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (hL : LoopAt q (Acc + 8) 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes Bad E1
      k2 9 10 11 12 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X2
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (hRG : RGlueAt q Done) (o3 K : Nat)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hx0 : StartOk w (T' + 1) x0)
    (hK : x0 40 = trs K)     (xsim : List (List Bool)) (ku0 ku1 ku2 kuN : Nat) (oR fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR A'R B'R Pd'R Pp'R Pj'R Pr'R PdFR PdTR okR yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR : Nat)
    (hReg : RegStageAt q (Done + 9) o3 oR k k2 fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR A'R B'R Pd'R Pp'R
      Pj'R Pr'R PdFR PdTR okR Bad yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR ku0 ku1 ku2 kuN dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR)
    (hRd : forall p1 ins p2, P = p1 ++ ins :: p2 -> RdAgree xs xsim ku0 ku1 ku2 kuN ins) :
    StageSpec xs q o o3 Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) (UPre w (T' + 1) K)
      ((((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\
        forall r, r < K -> (passE xsim (fun _ => []) (decL w s) (efP P (decL w s)) r (T' + 1)).2 = true) :=
  Found.Pnp999.full_reg_specD xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD h0 Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 hL hRG o3 K w T' s hs P sP hk2 hPw x0 hx0 hK _ _ (fun c => reg_spec xs xsim q (Done + 9) o3 oR k k2 fR ZR O0R FR T1R eFR eTR XR E0R X0R AR BR PpR PqR PjR PrR
    A'R B'R Pd'R Pp'R Pj'R Pr'R PdFR PdTR okR Bad yFR nFR yTR nTR yPR nPR ePR zPR wPR yRR nRR ku0 ku1 ku2 kuN dc0R dc1R dc2R dcNR dE0R d00R d10R dE1R d01R d11R dE2R d02R d12R dENR d0NR d1NR DoneR hReg
    w (decL w s) (efP P (decL w s)) (T' + 1) K (hkL xs k w (T' + 1) s hs c.1.1.1) (pcok xs xsim k2 ku0 ku1 ku2 kuN w s P sP hk2 (T' + 1) hRd c.1.1.2))

end Found.Pnp1000

#print axioms Found.Pnp1000.hkL
#print axioms Found.Pnp1000.pcok
#print axioms Found.Pnp1000.univ_spec
