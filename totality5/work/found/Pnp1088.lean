/-
  T330 piece 1088. found/Pnp1088 -- the whole log check within a step bound (route (a)-2, route
  R1, the time count (viii): full_pc_spec of Pnp994 as a StageSpecB: format, range, last record and
  the copy (Pnp1085), then the start check and the pc stage (Pnp1087); the program position
  register 9 keeps its start value through the first stage, so x0 9 of at most jK P bits is
  enough; the condition of the first stage is decided (Pnp996) to bound the rejecting runs).

  fullB: the bound. full_pc_specB: full_pc_spec as a StageSpecB.
    * fullB, full_pc_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1085
import found.Pnp1087

namespace Found.Pnp1088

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

def fullB (P : List IIns) (T' w cf J L : Nat) : Nat :=
  fB P T' w cf J L + (7 * (T' + 1) + 2) + (1 + (qK P w * (T' + 1) + 1))

theorem full_pc_specB (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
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
    (h9 : (x0 9).length <= jK P) (L : Nat) :
    StageSpecB xs q o Done Bad
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L)
      (fun y => UPre w (T' + 1) 0 y /\ forall r, 35 < r -> y r = x0 r)
      (((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1)))
      (fullB P T' w cf J L) := by
  have S1 := Found.Pnp1085.frla_specB xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD w T' s hs
    P sP hk2 hPw x0 hx0 Pf cf hIf hTf J hTJ hC hj0 L
  have hT : 0 < T' + 1 := Nat.zero_lt_succ T'
  refine Found.Pnp1011.stage_seqDB xs q o (Acc + 7) Done Bad _ _ _ _ _ _ _ S1 (fun c1 => ?_) ?_
  · have he : s = encLog w (decL w s) (T' + 1) := Found.Pnp952.fmt_good xs k w (T' + 1) s hs c1.1.1.1 c1.1.1.2
    have hk : nthS xs k = some (encLog w (decL w s) (T' + 1)) := by rw [← he]; exact hs
    have hp0 : (decL w s 0).pc < w := inp_lt _ P w 0 (c1.1.2 0 hT)
    have S2 := Found.Pnp1087.pcrun_specBF (h := hL) (hk := hk) (hk2 := hk2) (o0 := Acc + 7) (h0 := h0) (hT := hT)
      (hp0 := hp0) (x0 := x0)
    exact ⟨fun x hx hc => S2.1 x ⟨hx.1, c1.1.2, by rw [hx.2.2]; exact h9, hx.2.1⟩ hc,
      fun x hx hn => S2.2 x ⟨hx.1, c1.1.2, by rw [hx.2.2]; exact h9, hx.2.1⟩ hn⟩
  · cases Found.Pnp996.fmtC_dec xs k w (T' + 1) s hs with
    | inr n => exact Or.inr (fun c => n c.1.1)
    | inl f =>
      cases Found.Pnp996.all_dec (fun u => InP (decL w s) P w u) (Found.Pnp961.inP_dec (decL w s) P w) (T' + 1) with
      | inr n => exact Or.inr (fun c => n c.1.2)
      | inl a =>
        cases Nat.decEq (decL w s T').pc H with
        | isFalse n => exact Or.inr (fun c => n c.2)
        | isTrue eH => exact Or.inl ⟨⟨f, a⟩, eH⟩

end Found.Pnp1088

#print axioms Found.Pnp1088.full_pc_specB
