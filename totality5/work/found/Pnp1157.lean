/-
  T330 piece 1157. found/Pnp1157 -- format, range, last record and the copy with potential bounds
  (route (a)-2, PNP_MAP note 91 (c): frla_specB of Pnp1085 with frl_specP of Pnp1156 in place of
  Pnp1084; the copy to PcStart is to_pcstartB of Pnp1085, 7 T + 2 steps, and keeps register 9).

  frla_specP: frla_spec as a StageSpecB with bound fBP P T' w cf L Lj + (7 (T' + 1) + 2).
    * frla_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1085
import found.Pnp1156

namespace Found.Pnp1157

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
open Found.Pnp1156 (fBP frl_specP)
open Found.Pnp1085 (to_pcstartB)
open Found.Pnp779 (lead)
open Found.Pnp9 (pow2)

theorem frla_specP (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (H Acc Dl : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hL : LastAt q Done k H Acc Bad Dl) (hD : DupAt q Acc 19 18 1)
    (w T' : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (h0 : StartOk w (T' + 1) x0)
    (Pf cf : Nat) (hIf : forall l, binV l < Pf -> 6 * lead l + 3 <= cf) (hTf : (T' + 1) * (w + 2) <= Pf)
    (Lj : Nat) (hj0 : (x0 35).length <= Lj)
    (L : Nat) :
    StageSpecB xs q o (Acc + 7) Bad
      (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L)
      (fun y => PcStart w (T' + 1) y /\ (forall r, 35 < r -> y r = x0 r) /\ y 9 = x0 9)
      ((FmtC xs k w (T' + 1) s /\ forall u, u < T' + 1 -> InP (decL w s) P w u) /\ (decL w s T').pc = H)
      (fBP P T' w cf L Lj + (7 * (T' + 1) + 2)) := by
  have S := frl_specP xs q o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D H Acc Dl hF hG hR hL w T' s hs P sP hk2 hPw
    x0 h0.2.1 Pf cf hIf hTf Lj hj0 L
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y, b1, R1, ya, yT, yf⟩ := S.1 x hx hc
    obtain ⟨z, R2, hz⟩ := to_pcstartB xs q Acc hD w (T' + 1) x0 h0 y ya yT yf
    exact ⟨_, z, Nat.add_le_add_right b1 _, iruns_seq xs q N1 _ o Acc (Acc + 7) x y z R1 R2, hz⟩
  · obtain ⟨N1, y, b1, R1⟩ := S.2 x hx hn
    exact ⟨N1, y, Nat.le_trans b1 (Nat.le_add_right _ _), R1⟩

end Found.Pnp1157

#print axioms Found.Pnp1157.frla_specP
