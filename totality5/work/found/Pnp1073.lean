/-
  T330 piece 1073. found/Pnp1073 -- the pc stage with its bound read from the program (route
  (a)-2, route R1, the time count (viii): Pnp1070 with Q = qK P w and J = jK P of Pnp1072; the
  only remaining condition is that the program position register 9 starts with at most jK P bits,
  so the pc stage is a StageSpecB with bound qK P w * T + 1, a polynomial in |P|, costP P, w and T).

  pc_specK: this StageSpecB.
    * pc_specK.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1070
import found.Pnp1072

namespace Found.Pnp1073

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
theorem pc_specK :
    StageSpecB xs q o Done no
      (fun x => PcStart w T x /\ (lg 0).pc = 0 /\ (forall s, s < T -> InP lg P w s) /\ (x 9).length <= jK P)
      (fun y => UPre w T 0 y) (Valid lg P w T) (qK P w * T + 1) :=
  Found.Pnp1070.pc_specB xs q o Done k f Z O0 F T1 eF eT X1 yes no E1 k2 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
    PdF PdT X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h w lg T hk P sP hk2 (qK P w) (jK P)
    (fun s _ p1 ins p2 mm hP hp hw => round_ok P w (lg s).pc (lg s).out p1 ins p2 mm hP hp hw) (q2_ok P w)

end

end Found.Pnp1073

#print axioms Found.Pnp1073.pc_specK
