/-
  T330 piece 993. found/Pnp993 -- format, range and the last-record acceptance as one stage, then
  the start of the pc stage (route (a)-2, route R1: Pnp985 followed by the acceptance test of
  Pnp991; the registers outside 30 to 35 and 19 keep their start values, w stays in 2 and T in 19,
  so the copy of Pnp987 still yields PcStart).

  to_pcstart: from a state with w in 2, T in 19 and the start values outside 30..35, 19, the copy
  19 -> 18 reaches PcStart with the registers above 35 at their start values. frl_spec: format,
  glue, range and LastAt form one StageSpec from LInv x0 0 with T' + 1 in 34 to such a state,
  with condition FmtC, all records at places, and the pc of record T' equal to H. frla_spec: with
  the copy, the same to PcStart.
    * to_pcstart, frl_spec, frla_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp987
import found.Pnp988
import found.Pnp991

namespace Found.Pnp993

open Found.Pnp774 (IIns)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp948 (Dst)
open Found.Pnp951 (KDst LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp985 (FFr fr_specF)
open Found.Pnp987 (StartOk nil_reg bgt)
open Found.Pnp937 (PcStart)
open Found.Pnp991 (LastAt Fr5 last_spec)

theorem to_pcstart (xs : List (List Bool)) (q : List IIns) (D : Nat) (hD : DupAt q D 19 18 1) (w T : Nat)
    (x0 : Nat -> List Bool) (h0 : StartOk w T x0) (y : Nat -> List Bool) (ya : y 2 = trs w) (yT : y 19 = trs T)
    (yf : FFr 30 35 33 31 32 34 19 x0 y) :
    Exists fun N => Exists fun z => IRuns xs q N D y (D + 7) z /\ PcStart w T z /\ forall r, 35 < r -> z r = x0 r := by
  have hN := h0.2.2
  have y18 : y 18 = [] := by rw [yf 18 rfl rfl rfl rfl rfl rfl rfl]; exact hN 18 rfl
  have y1 : y 1 = [] := by rw [yf 1 rfl rfl rfl rfl rfl rfl rfl]; exact hN 1 rfl
  obtain ⟨z, R2, z19, z18, z1, zk⟩ := dup_run xs q D 19 18 1 hD rfl rfl rfl T y yT y1
  have g := nil_reg x0 y z hN yf zk
  refine ⟨_, z, R2, ?_, fun r hr => ?_⟩
  rotate_left
  · have l : forall c, c <= 35 -> Nat.beq r c = false := fun c hc => bgt r c hr hc
    rw [zk r (l 19 (Nat.le_add_right 19 16)) (l 18 (Nat.le_add_right 18 17)) (l 1 (Nat.le_add_right 1 34))]
    exact yf r (l 30 (Nat.le_add_right 30 5)) (l 35 (Nat.le_refl 35)) (l 33 (Nat.le_add_right 33 2)) (l 31 (Nat.le_add_right 31 4))
      (l 32 (Nat.le_add_right 32 3)) (l 34 (Nat.le_add_right 34 1)) (l 19 (Nat.le_add_right 19 16))
  refine ⟨by rw [z18, y18]; exact Found.Pnp785.app_nil' _, ?_, z1, ?_, g 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 27 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun m hm => ?_,
    g 26 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, z19⟩
  · rw [g 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; rfl
  · rw [zk 2 rfl rfl rfl]; exact ya
  · match m, hm with
    | 0, _ => exact g 20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 1, _ => exact g 21 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 2, _ => exact g 22 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 3, _ => exact g 23 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 4, _ => exact g 24 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | k + 5, hk => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) hk) (Nat.lt_irrefl 5)

theorem frl_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hL : LastAt q Done k H Acc Bad Dl)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (hT0 : x0 19 = trs (T' + 1)) :
    StageSpec xs q o Acc Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1))
      (fun y => y 2 = trs w /\ y 19 = trs (T' + 1) /\ FFr 30 35 33 31 32 34 19 x0 y)
      ((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) := by
  have DD : Dst 30 31 32 2 33 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have KD : KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have S := fr_specF xs q o 34 Dn k 30 31 32 2 33 Bad G 19 k2 35 Done E X A B Pp Pq Pj Pr R D hF DD KD hG hR
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl w (T' + 1) s hs P sP hk2 hPw x0 hT0
  have LS : forall y, (forall u, u < T' + 1 -> InP (decL w s) P w u) -> s = encLog w (decL w s) (T' + 1) ->
      StageSpec xs q Done Acc Bad
        (fun x => Found.Pnp967.RInv 30 31 32 2 w (T' + 1) x /\ x 19 = trs (T' + 1) /\ Fr5 y x) (Fr5 y)
        ((decL w s T').pc = H) := fun y hall he =>
    last_spec xs q Done k H Acc Bad Dl hL w (decL w s) T' (by rw [← he]; exact hs)
      (fun u hu => Found.Pnp988.inp_lt _ P w u (hall u hu)) y
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · have he : s = encLog w (decL w s) (T' + 1) := Found.Pnp952.fmt_good xs k w (T' + 1) s hs hc.1.1.1 hc.1.1.2
    obtain ⟨N1, y, R1, hy, yT, yf⟩ := S.1 x hx hc.1
    obtain ⟨N2, z, R2, zf⟩ := (LS y hc.1.2 he).1 y ⟨hy, yT, fun _ _ _ _ _ _ => rfl⟩ hc.2
    refine ⟨_, z, iruns_seq xs q N1 N2 o Done Acc x y z R1 R2, ?_, ?_, fun r r30 r35 r33 r31 r32 r34 r19 => ?_⟩
    · rw [zf 2 rfl rfl rfl rfl rfl]; exact hy.2.2.2
    · rw [zf 19 rfl rfl rfl rfl rfl]; exact yT
    · rw [zf r r30 r31 r32 r33 r34]; exact yf r r30 r35 r33 r31 r32 r34 r19
  · have DD' := DD
    obtain ⟨N0, y0, hr⟩ := Found.Pnp957.fmt_stage xs q o 34 Dn k 30 31 32 2 33 Bad G w (T' + 1) hF DD' KD s hs x0 x
      hx.1 hx.2
    cases hr with
    | inr hb => exact ⟨N0, y0, hb⟩
    | inl hf =>
      obtain ⟨_, _, he⟩ := hf
      have hk : nthS xs k = some (encLog w (decL w s) (T' + 1)) := by rw [← he]; exact hs
      have hc1 : FmtC xs k w (T' + 1) s := ⟨by rw [he]; exact Found.Pnp795.len_encLog w _ (T' + 1),
        Found.Pnp973.log_recG xs k w (decL w s) (T' + 1) hk (fun u _ => Found.Pnp973.dec_pc_le w _)⟩
      cases Found.Pnp967.all_or_first (fun u => InP (decL w s) P w u) (Found.Pnp961.inP_dec (decL w s) P w) (T' + 1) with
      | inr hf2 =>
        obtain ⟨t0, ht0, hn0, _⟩ := hf2
        exact S.2 x hx (fun c => hn0 (c.2 t0 ht0))
      | inl hall =>
        obtain ⟨N1, y, R1, hy, yT, _⟩ := S.1 x hx ⟨hc1, hall⟩
        obtain ⟨N2, z, R2⟩ := (LS y hall he).2 y ⟨hy, yT, fun _ _ _ _ _ _ => rfl⟩ (fun e => hn ⟨⟨hc1, hall⟩, e⟩)
        exact ⟨_, z, iruns_seq xs q N1 N2 o Done Bad x y z R1 R2⟩

theorem frla_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hL : LastAt q Done k H Acc Bad Dl) (hD : DupAt q Acc 19 18 1)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (h0 : StartOk w (T' + 1) x0) :
    StageSpec xs q o (Acc + 7) Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1))
      (fun y => PcStart w (T' + 1) y /\ forall r, 35 < r -> y r = x0 r)
      ((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H) := by
  have S := frl_spec xs q o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hL w T' s hs P sP hk2 hPw
    x0 h0.2.1
  refine ⟨fun x hx hc => ?_, S.2⟩
  obtain ⟨N1, y, R1, ya, yT, yf⟩ := S.1 x hx hc
  obtain ⟨N2, z, R2, hz⟩ := to_pcstart xs q Acc hD w (T' + 1) x0 h0 y ya yT yf
  exact ⟨_, z, iruns_seq xs q N1 N2 o Acc (Acc + 7) x y z R1 R2, hz⟩

end Found.Pnp993

#print axioms Found.Pnp993.to_pcstart
#print axioms Found.Pnp993.frl_spec
#print axioms Found.Pnp993.frla_spec
