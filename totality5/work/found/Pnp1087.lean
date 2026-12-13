/-
  T330 piece 1087. found/Pnp1087 -- the start check and the pc stage within a step bound, keeping
  the registers above 35 (route (a)-2, route R1, the time count (viii): Pnp1075 again, now with
  agreement with x0 above register 35 in the precondition and the postcondition; the accepting
  run of Pnp1066 keeps every register above 27 and the start check changes nothing, so the stage
  can sit before the register stage, which reads registers above 35).

  pc_specKF: the pc stage of Pnp1073 with the frame. pcrun_specBF: the start check and the pc stage.
    * pc_specKF, pcrun_specBF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1075

namespace Found.Pnp1087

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

open Found.Pnp1075 (pc0_specB)
open Found.Pnp961 (log_cases)
open Found.Pnp978 (bad_of_not_tr)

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
theorem pc_specKF (x0 : Nat -> List Bool) :
    StageSpecB xs q o Done no
      (fun x => PcStart w T x /\ (lg 0).pc = 0 /\ (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P /\
        forall r, 35 < r -> x r = x0 r)
      (fun y => UPre w T 0 y /\ forall r, 35 < r -> y r = x0 r) (Valid lg P w T) (qK P w * T + 1) := by
  have hQ := fun s (_ : s < T) p1 ins p2 mm (hP : P = p1 ++ ins :: p2) (hp : (lg s).pc = p1.length)
    (hw : w = (lg s).pc + mm) => Found.Pnp1072.round_ok P w (lg s).pc (lg s).out p1 ins p2 mm hP hp hw
  refine ⟨fun x hx hV => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N, y, bN, R, hU, hf⟩ := Found.Pnp1066.pc_accB (h := h) (hk := hk) (hk2 := hk2) (hV := hV) (h0 := hx.2.1)
      (x := x) (hS := hx.1) (Q := qK P w) (J := jK P) (hQ := hQ) (hJ := hx.2.2.2.1)
    exact ⟨N, y, bN, R, hU, fun r hr => (hf r (Nat.lt_of_le_of_lt (Nat.le_add_right 27 8) hr)).trans (hx.2.2.2.2 r hr)⟩
  · exact (Found.Pnp1073.pc_specK (h := h) (hk := hk) (hk2 := hk2)).2 x ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ hn

include h hk hk2 in
theorem pcrun_specBF (o0 : Nat) (h0 : Pc0At q o0 k o no) (hT : 0 < T) (hp0 : (lg 0).pc < w) (x0 : Nat -> List Bool) :
    StageSpecB xs q o0 Done no
      (fun x => PcStart w T x /\ (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P /\
        forall r, 35 < r -> x r = x0 r)
      (fun y => UPre w T 0 y /\ forall r, 35 < r -> y r = x0 r) ((lg 0).pc = 0 /\ Valid lg P w T) (1 + (qK P w * T + 1)) := by
  have S1 := pc0_specB xs q o0 k o no h0 w lg T hk hT hp0
    (fun x => (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P /\ forall r, 35 < r -> x r = x0 r)
  refine Found.Pnp1011.stage_seqDB xs q o0 o Done no _ _ _ _ _ 1 _ S1 (fun e0 => ?_)
    (match Nat.decEq (lg 0).pc 0 with
     | isTrue e => Or.inl e
     | isFalse n => Or.inr n)
  have S2 := pc_specKF (h := h) (hk := hk) (hk2 := hk2) (x0 := x0)
  exact ⟨fun x hx hc => S2.1 x ⟨hx.1, e0, hx.2.1, hx.2.2.1, hx.2.2.2⟩ hc,
    fun x hx hn => S2.2 x ⟨hx.1, e0, hx.2.1, hx.2.2.1, hx.2.2.2⟩ hn⟩

end

end Found.Pnp1087

#print axioms Found.Pnp1087.pc_specKF
#print axioms Found.Pnp1087.pcrun_specBF
