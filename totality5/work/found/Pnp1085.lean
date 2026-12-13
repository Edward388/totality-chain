/-
  T330 piece 1085. found/Pnp1085 -- format, range, last record and the copy within a step bound
  (route (a)-2, route R1, the time count (viii): the copy of Pnp993 that reaches PcStart is one
  copy of T ones, 7 T + 2 steps; it also keeps register 9 at its start value, the start of the
  program position register of the pc stage. With Pnp1084 this gives frla_spec of Pnp993 as a
  StageSpecB with bound fB P T' w cf J L + (7 (T' + 1) + 2)).

  to_pcstartB: to_pcstart with the step count and register 9. frla_specB: frla_spec as a StageSpecB.
    * to_pcstartB, frla_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1084

namespace Found.Pnp1085

open Found.Pnp774 (IIns binV)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp951 (LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp985 (FFr)
open Found.Pnp987 (StartOk nil_reg bgt)
open Found.Pnp937 (PcStart)
open Found.Pnp991 (LastAt)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1048 (rS)
open Found.Pnp1084 (fB frl_specB)
open Found.Pnp779 (lead)
open Found.Pnp9 (pow2)

theorem to_pcstartB (xs : List (List Bool)) (q : List IIns) (D : Nat) (hD : DupAt q D 19 18 1) (w T : Nat)
    (x0 : Nat -> List Bool) (h0 : StartOk w T x0) (y : Nat -> List Bool) (ya : y 2 = trs w) (yT : y 19 = trs T)
    (yf : FFr 30 35 33 31 32 34 19 x0 y) :
    Exists fun z => IRuns xs q (7 * T + 2) D y (D + 7) z /\ PcStart w T z /\ (forall r, 35 < r -> z r = x0 r) /\ z 9 = x0 9 := by
  have hN := h0.2.2
  have y18 : y 18 = [] := by rw [yf 18 rfl rfl rfl rfl rfl rfl rfl]; exact hN 18 rfl
  have y1 : y 1 = [] := by rw [yf 1 rfl rfl rfl rfl rfl rfl rfl]; exact hN 1 rfl
  obtain ⟨z, R2, z19, z18, z1, zk⟩ := dup_run xs q D 19 18 1 hD rfl rfl rfl T y yT y1
  have g := nil_reg x0 y z hN yf zk
  have z9 : z 9 = x0 9 := by
    rw [zk 9 rfl rfl rfl]
    exact yf 9 rfl rfl rfl rfl rfl rfl rfl
  refine ⟨z, R2, ?_, fun r hr => ?_, z9⟩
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

theorem frla_specB (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hL : LastAt q Done k H Acc Bad Dl) (hD : DupAt q Acc 19 18 1)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (h0 : StartOk w (T' + 1) x0)
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : (T' + 1) * (w + 2) <= Pf)
    (J : Nat) (hTJ : (T' + 1) * (w + 2) <= pow2 J) (hC : (encP P sP).length < pow2 J) (hj0 : (x0 35).length <= rS P w J)
    (L : Nat) :
    StageSpecB xs q o (Acc + 7) Bad
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L)
      (fun y => PcStart w (T' + 1) y /\ (forall r, 35 < r -> y r = x0 r) /\ y 9 = x0 9)
      ((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H)
      (fB P T' w cf J L + (7 * (T' + 1) + 2)) := by
  have S := frl_specB xs q o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hL w T' s hs P sP hk2 hPw
    x0 h0.2.1 Pf cf hIf hTf J hTJ hC hj0 L
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y, b1, R1, ya, yT, yf⟩ := S.1 x hx hc
    obtain ⟨z, R2, hz⟩ := to_pcstartB xs q Acc hD w (T' + 1) x0 h0 y ya yT yf
    exact ⟨_, z, Nat.add_le_add_right b1 _, iruns_seq xs q N1 _ o Acc (Acc + 7) x y z R1 R2, hz⟩
  · obtain ⟨N1, y, b1, R1⟩ := S.2 x hx hn
    exact ⟨N1, y, Nat.le_trans b1 (Nat.le_add_right _ _), R1⟩

end Found.Pnp1085

#print axioms Found.Pnp1085.to_pcstartB
#print axioms Found.Pnp1085.frla_specB
