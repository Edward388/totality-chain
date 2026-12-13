/-
  T330 piece 1075. found/Pnp1075 -- the start check and the pc stage within a step bound (route
  (a)-2, route R1, the time count (viii): the read of Pnp988 that checks that record 0 is at place
  0 takes one step, so it is a StageSpecB with bound 1; followed by the pc stage of Pnp1073 it is
  one StageSpecB from PcStart (with all records at places and register 9 of at most jK P bits) to
  UPre w T 0 with the condition "pc of record 0 is 0 and the log is valid" and bound
  1 + (qK P w * T + 1)).

  pc0_specB: pc0_spec with bound 1. pcrun_specB: the read and the pc stage in a row.
    * pc0_specB, pcrun_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1073
import found.Pnp988

namespace Found.Pnp1075

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp879 (Avoid)
open Found.Pnp885 (LoopAt Valid loop_run)
open Found.Pnp888 (loop_no)
open Found.Pnp927 (cs20 ne_beq f20)
open Found.Pnp933 (UPre fresh_hi)
open Found.Pnp936 (um_sregs)

open Found.Pnp774 (IIns)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp937 (PcStart pc_acc pc_rej)
open Found.Pnp961 (InP TrOk Fails log_cases app_cons_inj)
open Found.Pnp970 (StageSpec)
open Found.Pnp937 (PcStart)
open Found.Pnp978 (bad_of_not_tr)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1056 (bB)
open Found.Pnp1061 (lB)

open Found.Pnp1072 (jK qK round_ok q2_ok)

open Found.Pnp1072 (jK qK)
open Found.Pnp988 (Pc0At inp_lt)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp937 (PcStart)
open Found.Pnp961 (InP)

theorem pc0_specB (xs : List (List Bool)) (q : List IIns) (o k Ok Bad : Nat) (h : Pc0At q o k Ok Bad)
    (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T)) (hT : 0 < T) (hpc : (lg 0).pc < w)
    (Q : (Nat -> List Bool) -> Prop) :
    StageSpecB xs q o Ok Bad (fun x => PcStart w T x /\ Q x) (fun x => PcStart w T x /\ Q x) ((lg 0).pc = 0) 1 := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hpc
  have r := Found.Pnp799.irun1_rdx xs q o k 6 Bad Ok Bad h.rd
  have e : forall x : Nat -> List Bool, PcStart w T x -> Found.Pnp774.strAt xs k (binV (x 6)) = some (Found.Pnp807.ltB 0 (lg 0).pc) :=
    fun x hx => by
      rw [hx.2.1]
      have t := Found.Pnp811.strAt_log_pc xs k w lg T 0 0 hk hT hw
      rw [Nat.zero_mul] at t
      exact t
  refine ⟨fun x hx h0 => ⟨1, x, Nat.le_refl 1, ?_, hx⟩, fun x hx hn => ⟨1, x, Nat.le_refl 1, ?_⟩⟩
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

section
variable (xs : List (List Bool)) (q : List IIns) (o Done : Nat)
  (k f Z O0 F T1 eF eT X1 yes no E1 : Nat)
  (k2 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
  (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
  (h : LoopAt q o 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes no E1
      k2 9 10 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
  (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
  (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP))

include h hk hk2 in
theorem pcrun_specB (o0 : Nat) (h0 : Pc0At q o0 k o no) (hT : 0 < T) (hp0 : (lg 0).pc < w) :
    StageSpecB xs q o0 Done no
      (fun x => PcStart w T x /\ (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P)
      (fun y => UPre w T 0 y) ((lg 0).pc = 0 /\ Valid lg P w T) (1 + (qK P w * T + 1)) := by
  have S1 := pc0_specB xs q o0 k o no h0 w lg T hk hT hp0
    (fun x => (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P)
  refine Found.Pnp1011.stage_seqDB xs q o0 o Done no _ _ _ _ _ 1 _ S1 (fun e0 => ?_)
    (match Nat.decEq (lg 0).pc 0 with
     | isTrue e => Or.inl e
     | isFalse n => Or.inr n)
  have S2 := Found.Pnp1073.pc_specK (h := h) (hk := hk) (hk2 := hk2)
  exact ⟨fun x hx hc => S2.1 x ⟨hx.1, e0, hx.2.1, hx.2.2⟩ hc, fun x hx hn => S2.2 x ⟨hx.1, e0, hx.2.1, hx.2.2⟩ hn⟩

end

end Found.Pnp1075

#print axioms Found.Pnp1075.pc0_specB
#print axioms Found.Pnp1075.pcrun_specB
