/-
  T330 piece 988. found/Pnp988 -- the start check and the pc stage after format and range (route
  (a)-2, route R1: the pc stage of Pnp978 needs record 0 to be at place 0; with register 6 empty
  one read of bit 0 of the log checks it, since that bit is 0 < pc; then format, range, the copy,
  this check and the pc stage form one checking stage).

  Pc0At q o k Ok Bad: a read of string k at the position in register 6. pc0_spec: from PcStart
  (with 0 < T and the pc of record 0 below w) the read reaches Ok with the state unchanged when
  that pc is 0, and Bad otherwise. pre_pc_spec: frpc_spec, the read and pc_spec in a row, a
  StageSpec from the start to UPre w T 0 with the condition FmtC, all records at places, pc of
  record 0 is 0, and Valid.
    * Pc0At; inp_lt, pc0_spec, pre_pc_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp987
import found.Pnp978

namespace Found.Pnp988

open Found.Pnp774 (IIns inthI strAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp811 (strAt_log_pc)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp937 (PcStart)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp987 (StartOk frpc_spec)

theorem inp_lt (lg : Nat -> Ev) (P : List IIns) (w s : Nat) (h : InP lg P w s) : (lg s).pc < w :=
  match h with
  | ⟨_, _, _, _, _, _, _, l⟩ => l

structure Pc0At (q : List IIns) (o k Ok Bad : Nat) : Prop where
  rd : inthI q o = some (.rdx k 6 Bad Ok Bad)

theorem pc0_spec (xs : List (List Bool)) (q : List IIns) (o k Ok Bad : Nat) (h : Pc0At q o k Ok Bad)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T)) (hT : 0 < T) (hpc : (lg 0).pc < w)
    (Q : (Nat -> List Bool) -> Prop) :
    StageSpec xs q o Ok Bad (fun x => PcStart w T x /\ Q x) (fun x => PcStart w T x /\ Q x) ((lg 0).pc = 0) := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hpc
  have r := irun1_rdx xs q o k 6 Bad Ok Bad h.rd
  have e : forall x : Nat -> List Bool, PcStart w T x -> strAt xs k (Found.Pnp774.binV (x 6)) = some (Found.Pnp807.ltB 0 (lg 0).pc) :=
    fun x hx => by
      rw [hx.2.1]
      have t := strAt_log_pc xs k w lg T 0 0 hk hT hw
      rw [Nat.zero_mul] at t
      exact t
  refine ⟨fun x hx h0 => ⟨1, x, ?_, hx⟩, fun x hx hn => ⟨1, x, ?_⟩⟩
  · have r1 := r x
    rw [e x hx.1, h0] at r1
    exact r1
  · have r1 := r x
    rw [e x hx.1] at r1
    cases ep : (lg 0).pc with
    | zero => exact absurd ep hn
    | succ n =>
      rw [ep] at r1
      exact r1

theorem pre_pc_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Dc k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hD : DupAt q Dc 19 18 1) (h0 : Pc0At q (Dc + 7) k (Dc + 8) Bad)
    (Done f Z O0 F T1 eF eT X1 yes E1 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
    (X2 gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
    (hL : LoopAt q (Dc + 8) 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes Bad E1
      k2 9 10 11 12 E0 X0 A1 B1 Pp1 Pq1 Pj1 Pr1 A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X2
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
    (w T : Nat) (hT : 0 < T) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hx0 : StartOk w T x0) :
    StageSpec xs q o Done Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs T)
      (fun y => UPre w T 0 y /\ forall r, 35 < r -> y r = x0 r)
      ((FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u) /\ ((decL w s 0).pc = 0 /\ Valid (decL w s) P w T)) := by
  have S1 := frpc_spec xs q o Dn k Bad G k2 Dc E X A B Pp Pq Pj Pr R D hF hG hR hD w T s hs P sP hk2 hPw x0 hx0
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) T := Found.Pnp952.fmt_good xs k w T s hs hc.1.1.1 hc.1.1.2
    have hk : nthS xs k = some (encLog w (decL w s) T) := by rw [← he]; exact hs
    obtain ⟨N1, y1, R1, h1⟩ := S1.1 x hx hc.1
    have hp0 : (decL w s 0).pc < w := inp_lt _ P w 0 (hc.1.2 0 hT)
    obtain ⟨N2, y2, R2, h2, f2⟩ := (pc0_spec xs q (Dc + 7) k (Dc + 8) Bad h0 w (decL w s) T hk hT hp0
      (fun y => forall r, 35 < r -> y r = x0 r)).1 y1 h1 hc.2.1
    obtain ⟨N3, y3, R3, h3, f3⟩ := Found.Pnp937.pc_acc (h := hL) (hk := hk) (hk2 := hk2) (hV := hc.2.2) (h0 := hc.2.1)
      (x := y2) (hS := h2)
    exact ⟨_, y3, iruns_seq xs q _ N3 o (Dc + 8) Done x y2 y3
      (iruns_seq xs q N1 N2 o (Dc + 7) (Dc + 8) x y1 y2 R1 R2) R3, h3,
      fun r hr => (f3 r (Nat.lt_of_le_of_lt (Nat.le_add_right 27 8) hr)).trans (f2 r hr)⟩
  · have DD : Found.Pnp948.Dst 30 31 32 2 33 :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have KD : Found.Pnp951.KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨N0, y0, hr⟩ := Found.Pnp957.fmt_stage xs q o 34 Dn k 30 31 32 2 33 Bad G w T hF DD KD s hs x0 x hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N0, y0, hb⟩
    | inl hf =>
      obtain ⟨_, _, he⟩ := hf
      have hk : nthS xs k = some (encLog w (decL w s) T) := by rw [← he]; exact hs
      have hc1 : FmtC xs k w T s := ⟨by rw [he]; exact len_encLog w _ T,
        Found.Pnp973.log_recG xs k w (decL w s) T hk (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
      cases Found.Pnp967.all_or_first (fun u => InP (decL w s) P w u) (Found.Pnp961.inP_dec (decL w s) P w) T with
      | inr hf2 =>
        obtain ⟨t0, ht0, hn0, _⟩ := hf2
        exact S1.2 x hx (fun c => hn0 (c.2 t0 ht0))
      | inl hall =>
        obtain ⟨N1, y1, R1, h1⟩ := S1.1 x hx ⟨hc1, hall⟩
        have hp0 : (decL w s 0).pc < w := inp_lt _ P w 0 (hall 0 hT)
        have P0 := pc0_spec xs q (Dc + 7) k (Dc + 8) Bad h0 w (decL w s) T hk hT hp0
          (fun y => forall r, 35 < r -> y r = x0 r)
        cases Nat.decEq (decL w s 0).pc 0 with
        | isFalse n0 =>
          obtain ⟨N2, y2, R2⟩ := P0.2 y1 h1 n0
          exact ⟨_, y2, iruns_seq xs q N1 N2 o (Dc + 7) Bad x y1 y2 R1 R2⟩
        | isTrue e0 =>
          obtain ⟨N2, y2, R2, h2⟩ := P0.1 y1 h1 e0
          obtain ⟨N3, y3, R3⟩ := (Found.Pnp978.pc_spec (h := hL) (hk := hk) (hk2 := hk2)).2 y2 ⟨h2.1, e0, hall⟩
            (fun hv => hn ⟨⟨hc1, hall⟩, e0, hv⟩)
          exact ⟨_, y3, iruns_seq xs q _ N3 o (Dc + 8) Bad x y2 y3
            (iruns_seq xs q N1 N2 o (Dc + 7) (Dc + 8) x y1 y2 R1 R2) R3⟩

end Found.Pnp988

#print axioms Found.Pnp988.inp_lt
#print axioms Found.Pnp988.pc0_spec
#print axioms Found.Pnp988.pre_pc_spec
