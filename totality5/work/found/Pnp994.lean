/-
  T330 piece 994. found/Pnp994 -- the universal check up to the register stage (route (a)-2, route
  R1: Pnp988 with the format and range stage of Pnp993, which also tests that the last record is
  at the accept place H; from the start state the run reaches the end of the pc stage with UPre
  and the registers above 35 at their start values exactly when the log is well formed, every
  record is at a place, the last record is at H, record 0 is at 0 and the log is Valid, and Bad
  otherwise).

  full_pc_spec: this StageSpec, for T = T' + 1 records.
    * full_pc_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp993

namespace Found.Pnp994

open Found.Pnp774 (IIns)
open Found.Pnp795 (encLog len_encLog)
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
open Found.Pnp988 (Pc0At pc0_spec inp_lt)
open Found.Pnp991 (LastAt)

theorem full_pc_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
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
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hx0 : StartOk w (T' + 1) x0) :
    StageSpec xs q o Done Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1))
      (fun y => UPre w (T' + 1) 0 y /\ forall r, 35 < r -> y r = x0 r)
      (((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) /\
        ((decL w s 0).pc = 0 /\ Valid (decL w s) P w (T' + 1))) := by
  have hT : 0 < T' + 1 := Nat.zero_lt_succ T'
  have S1 := Found.Pnp993.frla_spec xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hLa hD w T' s hs
    P sP hk2 hPw x0 hx0
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) (T' + 1) := Found.Pnp952.fmt_good xs k w (T' + 1) s hs hc.1.1.1.1 hc.1.1.1.2
    have hk : nthS xs k = some (encLog w (decL w s) (T' + 1)) := by rw [← he]; exact hs
    obtain ⟨N1, y1, R1, h1⟩ := S1.1 x hx hc.1
    have hp0 : (decL w s 0).pc < w := inp_lt _ P w 0 (hc.1.1.2 0 hT)
    obtain ⟨N2, y2, R2, h2, f2⟩ := (pc0_spec xs q (Acc + 7) k (Acc + 8) Bad h0 w (decL w s) (T' + 1) hk hT hp0
      (fun y => forall r, 35 < r -> y r = x0 r)).1 y1 h1 hc.2.1
    obtain ⟨N3, y3, R3, h3, f3⟩ := Found.Pnp937.pc_acc (h := hL) (hk := hk) (hk2 := hk2) (hV := hc.2.2) (h0 := hc.2.1)
      (x := y2) (hS := h2)
    exact ⟨_, y3, iruns_seq xs q _ N3 o (Acc + 8) Done x y2 y3
      (iruns_seq xs q N1 N2 o (Acc + 7) (Acc + 8) x y1 y2 R1 R2) R3, h3,
      fun r hr => (f3 r (Nat.lt_of_le_of_lt (Nat.le_add_right 27 8) hr)).trans (f2 r hr)⟩
  · have DD : Found.Pnp948.Dst 30 31 32 2 33 :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have KD : Found.Pnp951.KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨N0, y0, hr⟩ := Found.Pnp957.fmt_stage xs q o 34 Dn k 30 31 32 2 33 Bad G w (T' + 1) hF DD KD s hs x0 x hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N0, y0, hb⟩
    | inl hf =>
      obtain ⟨_, _, he⟩ := hf
      have hk : nthS xs k = some (encLog w (decL w s) (T' + 1)) := by rw [← he]; exact hs
      have hc1 : FmtC xs k w (T' + 1) s := ⟨by rw [he]; exact len_encLog w _ (T' + 1),
        Found.Pnp973.log_recG xs k w (decL w s) (T' + 1) hk (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
      cases Found.Pnp967.all_or_first (fun u => InP (decL w s) P w u) (Found.Pnp961.inP_dec (decL w s) P w) (T' + 1) with
      | inr hf2 =>
        obtain ⟨t0, ht0, hn0, _⟩ := hf2
        exact S1.2 x hx (fun c => hn0 (c.1.2 t0 ht0))
      | inl hall =>
       cases Nat.decEq (decL w s T').pc H with
       | isFalse nH => exact S1.2 x hx (fun c => nH c.2)
       | isTrue eH =>
        obtain ⟨N1, y1, R1, h1⟩ := S1.1 x hx ⟨⟨hc1, hall⟩, eH⟩
        have hp0 : (decL w s 0).pc < w := inp_lt _ P w 0 (hall 0 hT)
        have P0 := pc0_spec xs q (Acc + 7) k (Acc + 8) Bad h0 w (decL w s) (T' + 1) hk hT hp0
          (fun y => forall r, 35 < r -> y r = x0 r)
        cases Nat.decEq (decL w s 0).pc 0 with
        | isFalse n0 =>
          obtain ⟨N2, y2, R2⟩ := P0.2 y1 h1 n0
          exact ⟨_, y2, iruns_seq xs q N1 N2 o (Acc + 7) Bad x y1 y2 R1 R2⟩
        | isTrue e0 =>
          obtain ⟨N2, y2, R2, h2⟩ := P0.1 y1 h1 e0
          obtain ⟨N3, y3, R3⟩ := (Found.Pnp978.pc_spec (h := hL) (hk := hk) (hk2 := hk2)).2 y2 ⟨h2.1, e0, hall⟩
            (fun hv => hn ⟨⟨⟨hc1, hall⟩, eH⟩, e0, hv⟩)
          exact ⟨_, y3, iruns_seq xs q _ N3 o (Acc + 8) Bad x y2 y3
            (iruns_seq xs q N1 N2 o (Acc + 7) (Acc + 8) x y1 y2 R1 R2) R3⟩

end Found.Pnp994

#print axioms Found.Pnp994.full_pc_spec
