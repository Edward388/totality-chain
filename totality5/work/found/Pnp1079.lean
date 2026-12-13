/-
  T330 piece 1079. found/Pnp1079 -- the last-record acceptance stage within a step bound (route
  (a)-2, route R1, the time count (viii): the run to the last record (Pnp1078) followed by the
  acceptance test (Pnp1076) with register 30 of at most T' (cF w c + 2) + 1 bits; so the stage of
  Pnp991 is a StageSpecB with bound lpB L T' w c + aB w (T' (cF w c + 2) + 1) when registers 30,
  33, 34 start with at most L bits).

  last_specB: last_spec as a StageSpecB.
    * last_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1078
import found.Pnp1076

namespace Found.Pnp1079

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
open Found.Pnp1037 (cF)

open Found.Pnp1078 (lpB last_preB)
open Found.Pnp1076 (aB acc_specFB)
open Found.Pnp1011 (StageSpecB)

theorem last_specB (P c : Nat) (hIc : forall l, binV l < P -> 6 * Found.Pnp779.lead l + 3 <= c)
    (xs : List (List Bool)) (q : List IIns) (o k H Acc Bad Dn : Nat) (h : LastAt q o k H Acc Bad Dn)
    (w : Nat) (lg : Nat -> Ev) (T' : Nat) (hk : nthS xs k = some (encLog w lg (T' + 1)))
    (hpw : forall u, u < T' + 1 -> (lg u).pc < w) (x0 : Nat -> List Bool) (L : Nat) (hT : T' * (w + 2) <= P) :
    StageSpecB xs q o Acc Bad
      (fun x => RInv 30 31 32 2 w (T' + 1) x /\ x 19 = trs (T' + 1) /\ Fr5 x0 x /\
        (x 30).length <= L /\ (x 33).length <= L /\ (x 34).length <= L) (Fr5 x0)
      ((lg T').pc = H) (lpB L T' w c + aB w (T' * (cF w c + 2) + 1)) := by
  have A := fun y => acc_specFB xs q Dn k 30 33 31 H Acc Bad h.ac rfl rfl rfl w lg (T' + 1) T' hk (Nat.lt_succ_self T')
    (hpw T' (Nat.lt_succ_self T')) y (T' * (cF w c + 2) + 1)
  refine ⟨fun x hx hH => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, b1, R1, l1, p30, p31, p33, f1⟩ := last_preB P c hIc xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x
      hx.1 hx.2.1 hx.2.2.1 L hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 hT
    obtain ⟨N2, y2, b2, R2, _, _, f2⟩ := (A y1).1 y1 ⟨p30, p31, p33, l1, fun _ _ _ _ => rfl⟩ hH
    exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Dn Acc x y1 y2 R1 R2,
      fun r r30 r31 r32 r33 r34 => (f2 r r30 r33 r31).trans (f1 r r30 r31 r32 r33 r34)⟩
  · obtain ⟨N1, y1, b1, R1, l1, p30, p31, p33, _⟩ := last_preB P c hIc xs q o k H Acc Bad Dn h w lg T' hk hpw x0 x
      hx.1 hx.2.1 hx.2.2.1 L hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 hT
    obtain ⟨N2, y2, b2, R2⟩ := (A y1).2 y1 ⟨p30, p31, p33, l1, fun _ _ _ _ => rfl⟩ hn
    exact ⟨_, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o Dn Bad x y1 y2 R1 R2⟩

end Found.Pnp1079

#print axioms Found.Pnp1079.last_specB
