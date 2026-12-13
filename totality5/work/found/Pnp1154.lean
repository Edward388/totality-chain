/-
  T330 piece 1154. found/Pnp1154 -- the last-record acceptance stage with a potential bound (route
  (a)-2, PNP_MAP note 91 (c): Pnp1079 with the run to the last record of Pnp1153 and the acceptance
  test of Pnp1152; the stage of Pnp991 is a StageSpecB with bound
  lpP L T' w + aBP w (T' (cP w + 2) + 1), linear in T' with a slope that depends on w alone, when
  registers 30, 33, 34 start with at most L bits).

  last_specP.
    * last_specP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1079
import found.Pnp1152
import found.Pnp1153

namespace Found.Pnp1154

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_cons)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp948 (Dst)
open Found.Pnp951 (FmtLoopAt KDst LInv)
open Found.Pnp960 (AccChkAt)
open Found.Pnp967 (RInv)
open Found.Pnp970 (StageSpec)
open Found.Pnp990 (acc_specF)

open Found.Pnp991 (LastAt Fr5)
open Found.Pnp1143 (cP)

open Found.Pnp1153 (lpP last_preP)
open Found.Pnp1152 (aBP acc_specP)
open Found.Pnp1011 (StageSpecB)

theorem last_specP
    (xs : List (List Bool)) (q : List IIns) (o k H Acc Bad Dn : Nat) (h : LastAt q o k H Acc Bad Dn)
    (w : Nat) (lg : Nat -> Ev) (T' : Nat) (hk : nthS xs k = some (encLog w lg (T' + 1)))
    (hpw : forall u, u < T' + 1 -> (lg u).pc < w) (x0 : Nat -> List Bool) (L : Nat) :
    StageSpecB xs q o Acc Bad
      (fun x => RInv 30 31 32 2 w (T' + 1) x /\ x 19 = trs (T' + 1) /\ Fr5 x0 x /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L) (Fr5 x0)
      ((lg T').pc = H) (lpP L T' w + aBP w (T' * (cP w + 2) + 1)) := by
  have A := fun y => acc_specP xs q Dn k 30 33 31 H Acc Bad h.ac rfl rfl rfl w lg (T' + 1) T' hk (Nat.lt_succ_self T')
    (hpw T' (Nat.lt_succ_self T')) y (T' * (cP w + 2) + 1)
  refine ⟨fun x hx hH => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, _, l1, p30, p31, p33, f1⟩ := last_preP xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x
      hx.1 hx.2.1 hx.2.2.1 L hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
    obtain ⟨N2, y2, b2, R2, _, _, f2⟩ := (A y1).1 y1 ⟨p30, p31, p33, l1, fun _ _ _ _ => rfl⟩ hH
    exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Dn Acc x y1 y2 R1 R2,
      fun r r30 r31 r32 r33 r34 => (f2 r r30 r33 r31).trans (f1 r r30 r31 r32 r33 r34)⟩
  · obtain ⟨N1, y1, b1, R1, _, l1, p30, p31, p33, _⟩ := last_preP xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x
      hx.1 hx.2.1 hx.2.2.1 L hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
    obtain ⟨N2, y2, b2, R2⟩ := (A y1).2 y1 ⟨p30, p31, p33, l1, fun _ _ _ _ => rfl⟩ hn
    exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Dn Bad x y1 y2 R1 R2⟩

end Found.Pnp1154

#print axioms Found.Pnp1154.last_specP
