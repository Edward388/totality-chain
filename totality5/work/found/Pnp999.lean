/-
  T330 piece 999. found/Pnp999 -- chaining a stage whose correctness needs the earlier condition
  (route (a)-2, route R1: the register stage of Pnp976 is stated for a log string s that already
  equals encLog w lg T and for a checked program; these hold only when the format and pc
  conditions hold, so the second stage of the chain may depend on the first condition: when the
  first condition fails the first stage already rejects).

  stage_seqD: like stage_seq (Pnp970) with the second stage given under the first condition.
  glue_chainD, full_reg_specD: Pnp997 with the dependent second stage.
    * stage_seqD, glue_chainD, full_reg_specD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp997

namespace Found.Pnp999

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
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
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk)
open Found.Pnp988 (Pc0At)
open Found.Pnp991 (LastAt)
open Found.Pnp997 (RGlueAt rglue_spec)

theorem stage_seqD (xs : List (List Bool)) (q : List IIns) (o o1 o2 Bad : Nat)
    (Pre Mid Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop)
    (h1 : StageSpec xs q o o1 Bad Pre Mid C1) (h2 : C1 -> StageSpec xs q o1 o2 Bad Mid Post C2) (d1 : C1 \/ (C1 -> False)) :
    StageSpec xs q o o2 Bad Pre Post (C1 /\ C2) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, R1, m1⟩ := h1.1 x hx hc.1
    obtain ⟨N2, y2, R2, p2⟩ := (h2 hc.1).1 y1 m1 hc.2
    exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o1 o2 x y1 y2 R1 R2, p2⟩
  · cases d1 with
    | inr n1 => exact h1.2 x hx n1
    | inl c1 =>
      obtain ⟨N1, y1, R1, m1⟩ := h1.1 x hx c1
      obtain ⟨N2, y2, R2⟩ := (h2 c1).2 y1 m1 (fun c2 => hn ⟨c1, c2⟩)
      exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o1 Bad x y1 y2 R1 R2⟩

theorem glue_chainD (xs : List (List Bool)) (q : List IIns) (o D o3 Bad w T K : Nat) (h : RGlueAt q D)
    (x0 : Nat -> List Bool) (hK : x0 40 = trs K) (Pre Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop)
    (d1 : C1 \/ (C1 -> False))
    (S1 : StageSpec xs q o D Bad Pre (fun y => UPre w T 0 y /\ forall r, 35 < r -> y r = x0 r) C1)
    (S2 : C1 -> StageSpec xs q (D + 9) o3 Bad (fun x => UPre w T 0 x /\ x 25 = trs K) Post C2) :
    StageSpec xs q o o3 Bad Pre Post (C1 /\ C2) := by
  have S12 := Found.Pnp970.stage_seq xs q o D (D + 9) Bad Pre _ _ C1 True S1 (rglue_spec xs q D Bad w T K h x0 hK) d1
  have S := stage_seqD xs q o (D + 9) o3 Bad Pre _ Post (C1 /\ True) C2 S12 (fun c => S2 c.1)
    (match d1 with | Or.inl c => Or.inl ⟨c, True.intro⟩ | Or.inr n => Or.inr (fun c => n c.1))
  exact ⟨fun x hx hc => S.1 x hx ⟨⟨hc.1, True.intro⟩, hc.2⟩, fun x hx hn => S.2 x hx (fun c => hn ⟨c.1.1, c.2⟩)⟩

theorem full_reg_specD (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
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
    (hK : x0 40 = trs K) (Post : (Nat -> List Bool) -> Prop) (C2 : Prop)
    (S2 : (((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) ->
      StageSpec xs q (Done + 9) o3 Bad (fun x => UPre w (T' + 1) 0 x /\ x 25 = trs K) Post C2) :
    StageSpec xs q o o3 Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) Post
      ((((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\ C2) :=
  glue_chainD xs q o Done o3 Bad w (T' + 1) K hRG x0 hK _ Post _ C2 (Found.Pnp996.cpc_dec xs k w T' H s hs P)
    (Found.Pnp994.full_pc_spec xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD h0
      Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT
      X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 hL w T' s hs P sP hk2 hPw x0 hx0) S2

end Found.Pnp999

#print axioms Found.Pnp999.stage_seqD
#print axioms Found.Pnp999.glue_chainD
#print axioms Found.Pnp999.full_reg_specD
