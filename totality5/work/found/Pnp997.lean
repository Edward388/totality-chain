/-
  T330 piece 997. found/Pnp997 -- the glue before the register stage and the chain through it
  (route (a)-2, route R1: after the pc stage the register stage of Pnp976 wants K ones in register
  25; K is kept in register 40, above 35, so it still has its start value; clears of 25 and 17 and a
  copy of 40 into 25 with scratch 17 do it, and UPre is untouched since it does not mention 17, 25,
  40).

  RGlueAt q o: the clears at o, o + 1 and the copy at o + 2, exit o + 9. rglue_spec: the glue as a
  StageSpec with condition True. glue_chain: a stage to UPre w T 0 with the start values above 35
  and a decided condition, the glue and a stage from UPre w T 0 with K in 25 chain into one stage.
  full_reg_spec: glue_chain applied to full_pc_spec (Pnp994) with the decision cpc_dec (Pnp996).
    * RGlueAt; upre_keep, rglue_spec, glue_chain, full_reg_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp996

namespace Found.Pnp997

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp970 (StageSpec stage_seq)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk)
open Found.Pnp988 (Pc0At)
open Found.Pnp991 (LastAt)

structure RGlueAt (q : List IIns) (o : Nat) : Prop where
  c25 : ClrAt q o 25 (o + 1)
  c17 : ClrAt q (o + 1) 17 (o + 2)
  du : DupAt q (o + 2) 40 25 17

theorem upre_keep (w T t : Nat) (x y : Nat -> List Bool) (hU : UPre w T t x)
    (hk : forall r, Nat.beq r 25 = false -> Nat.beq r 17 = false -> Nat.beq r 40 = false -> y r = x r) :
    UPre w T t y := by
  obtain ⟨a1, a2, a3, a4, a5, a7, a8, a11, a12, a14, az, a13, a19, a0⟩ := hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m hm => ?_, ?_, ?_, ?_⟩
  · rw [hk 1 rfl rfl rfl]; exact a1
  · rw [hk 2 rfl rfl rfl]; exact a2
  · rw [hk 3 rfl rfl rfl]; exact a3
  · rw [hk 4 rfl rfl rfl]; exact a4
  · rw [hk 5 rfl rfl rfl]; exact a5
  · rw [hk 7 rfl rfl rfl]; exact a7
  · rw [hk 8 rfl rfl rfl]; exact a8
  · rw [hk 11 rfl rfl rfl]; exact a11
  · rw [hk 12 rfl rfl rfl]; exact a12
  · rw [hk 14 rfl rfl rfl]; exact a14
  · match m, hm with
    | 0, _ => rw [hk (cs20 0) rfl rfl rfl]; exact az 0 (Nat.zero_lt_succ 4)
    | 1, _ => rw [hk (cs20 1) rfl rfl rfl]; exact az 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
    | 2, _ => rw [hk (cs20 2) rfl rfl rfl]; exact az 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))
    | 3, _ => rw [hk (cs20 3) rfl rfl rfl]; exact az 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
    | 4, _ => rw [hk (cs20 4) rfl rfl rfl]; exact az 4 (Nat.lt_succ_self 4)
    | k + 5, hk5 => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) hk5) (Nat.lt_irrefl 5)
  · rw [hk 13 rfl rfl rfl]; exact a13
  · rw [hk 19 rfl rfl rfl]; exact a19
  · rw [hk 0 rfl rfl rfl]; exact a0

theorem rglue_spec (xs : List (List Bool)) (q : List IIns) (o Bad w T K : Nat) (h : RGlueAt q o)
    (x0 : Nat -> List Bool) (hK : x0 40 = trs K) :
    StageSpec xs q o (o + 9) Bad (fun x => UPre w T 0 x /\ forall r, 35 < r -> x r = x0 r)
      (fun y => UPre w T 0 y /\ y 25 = trs K) True := by
  refine ⟨fun x hx _ => ?_, fun _ _ hn => absurd True.intro hn⟩
  obtain ⟨y1, R1, y125, k1⟩ := clr_run xs q o 25 (o + 1) h.c25 (x 25) x rfl
  obtain ⟨y2, R2, y217, k2⟩ := clr_run xs q (o + 1) 17 (o + 2) h.c17 (y1 17) y1 rfl
  have x40 : y2 40 = trs K := by
    rw [k2 40 rfl, k1 40 rfl, hx.2 40 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 35) (Nat.le_add_right 36 4))]
    exact hK
  obtain ⟨y3, R3, _, y325, _, k3⟩ := dup_run xs q (o + 2) 40 25 17 h.du rfl rfl rfl K y2 x40 y217
  have e9 : o + 2 + 7 = o + 9 := Nat.add_assoc o 2 7
  rw [e9] at R3
  refine ⟨_, y3, iruns_seq xs q _ _ o (o + 2) (o + 9) x y2 y3 (iruns_seq xs q _ _ o (o + 1) (o + 2) x y1 y2 R1 R2) R3,
    upre_keep w T 0 x y3 hx.1 (fun r r25 r17 r40 => by rw [k3 r r40 r25 r17, k2 r r17, k1 r r25]), ?_⟩
  rw [y325, k2 25 rfl, y125]
  exact Found.Pnp785.app_nil' _

theorem glue_chain (xs : List (List Bool)) (q : List IIns) (o D o3 Bad w T K : Nat) (h : RGlueAt q D)
    (x0 : Nat -> List Bool) (hK : x0 40 = trs K) (Pre Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop)
    (d1 : C1 \/ (C1 -> False))
    (S1 : StageSpec xs q o D Bad Pre (fun y => UPre w T 0 y /\ forall r, 35 < r -> y r = x0 r) C1)
    (S2 : StageSpec xs q (D + 9) o3 Bad (fun x => UPre w T 0 x /\ x 25 = trs K) Post C2) :
    StageSpec xs q o o3 Bad Pre Post (C1 /\ C2) := by
  have S12 := stage_seq xs q o D (D + 9) Bad Pre _ _ C1 True S1 (rglue_spec xs q D Bad w T K h x0 hK) d1
  have S := stage_seq xs q o (D + 9) o3 Bad Pre _ Post (C1 /\ True) C2 S12 S2
    (match d1 with | Or.inl c => Or.inl ⟨c, True.intro⟩ | Or.inr n => Or.inr (fun c => n c.1))
  exact ⟨fun x hx hc => S.1 x hx ⟨⟨hc.1, True.intro⟩, hc.2⟩, fun x hx hn => S.2 x hx (fun c => hn ⟨c.1.1, c.2⟩)⟩

theorem full_reg_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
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
    (S2 : StageSpec xs q (Done + 9) o3 Bad (fun x => UPre w (T' + 1) 0 x /\ x 25 = trs K) Post C2) :
    StageSpec xs q o o3 Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) Post
      ((((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) /\ C2) :=
  glue_chain xs q o Done o3 Bad w (T' + 1) K hRG x0 hK _ Post _ C2 (Found.Pnp996.cpc_dec xs k w T' H s hs P)
    (Found.Pnp994.full_pc_spec xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD h0
      Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT
      X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 hL w T' s hs P sP hk2 hPw x0 hx0) S2

end Found.Pnp997

#print axioms Found.Pnp997.upre_keep
#print axioms Found.Pnp997.rglue_spec
#print axioms Found.Pnp997.glue_chain
#print axioms Found.Pnp997.full_reg_spec
