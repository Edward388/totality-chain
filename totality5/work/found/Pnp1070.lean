/-
  T330 piece 1070. found/Pnp1070 -- the pc stage as a bounded checking stage (route (a)-2, route
  R1, the time count (viii): on a log with a wrong transition the loop of Pnp888 reaches no within
  Q (s0 + 2) <= Q T steps (Pnp1069), and on a valid log it reaches the register stage within
  Q T + 1 steps (Pnp1066); so the pc stage of Pnp978 is a StageSpecB of Pnp1011 with bound Q T + 1
  when every record's step costs at most Q - 2, 40 w + 32 <= Q, and the program position starts
  with at most J bits).

  pc_rejB: pc_rej with the bound. pc_specB: pc_spec as a StageSpecB.
    * pc_rejB, pc_specB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp978
import found.Pnp1066
import found.Pnp1069
import found.Pnp1011

namespace Found.Pnp1070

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
theorem pc_rejB (s0 : Nat) (h0 : (lg 0).pc = 0) (hV : Valid lg P w (s0 + 1)) (hT0 : s0 + 1 < T) (hpc1 : (lg (s0 + 1)).pc < w)
    (hbad : forall (p1 : List IIns) (ins : IIns) (p2 : List IIns), P = p1 ++ ins :: p2 -> (lg s0).pc = p1.length ->
      (lg (s0 + 1)).pc = nextPc (lg s0).pc (lg s0).out (some ins) -> False)
    (x : Nat -> List Bool) (hS : PcStart w T x) (Q J : Nat)
    (hQ : forall s, s < T -> forall (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat), P = p1 ++ ins :: p2 ->
      (lg s).pc = p1.length -> w = (lg s).pc + mm ->
      26 * (lg s).pc + 15 * mm + 31 + (J + bB p1 ins (lg s).out) + 2 <= Q /\ lB p1 ins (lg s).out <= J)
    (hQ2 : 40 * w + 32 <= Q) (hJ : (x 9).length <= J) :
    Exists fun N => Exists fun y => N <= Q * T + 1 /\ IRuns xs q N o x no y := by
  obtain ⟨a18, a6, a1, a2, a7, a3, a4, a5, a8, a27, a0, a11, a12, az, a26, _, _, _⟩ := hS
  have o6 : Found.Pnp819.ones (x 6) = 0 :=
    Nat.le_antisymm (Found.Pnp1030.ones_le (x 6) 0 (by rw [a6]; exact Nat.zero_lt_one)) (Nat.zero_le _)
  obtain ⟨N, y, bN, R⟩ := Found.Pnp1069.loop_noB xs q o 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes no E1 k2 9 10 11 12 E0 X0 A B Pp Pq
    Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h um_sregs w lg T hk P sP
    hk2 s0 hV hT0 (Found.Pnp765.le_ex _ _ (Nat.le_of_lt hpc1)) hpc1 hbad
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ Q J hQ hQ2 (s0 + 1) 0 T x (Nat.zero_add _) (Nat.zero_add T)
    a18 (by rw [a6]; exact (Nat.zero_mul (w + 2)).symm) a1 a2 a7 a3 a4 a5 a8 a27 a0 a11 a12 az
    ⟨0, a26, ⟨fun hd _ => Nat.noConfusion hd, fun _ => h0.symm⟩⟩ hJ
  rw [o6, Nat.mul_zero, Nat.zero_add] at bN
  exact ⟨N, y, Nat.le_trans bN (Nat.le_trans (Nat.mul_le_mul_left Q hT0) (Nat.le_succ _)), R⟩

include h hk hk2 in
theorem pc_specB (Q J : Nat)
    (hQ : forall s, s < T -> forall (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat), P = p1 ++ ins :: p2 ->
      (lg s).pc = p1.length -> w = (lg s).pc + mm ->
      26 * (lg s).pc + 15 * mm + 31 + (J + bB p1 ins (lg s).out) + 2 <= Q /\ lB p1 ins (lg s).out <= J)
    (hQ2 : 40 * w + 32 <= Q) :
    StageSpecB xs q o Done no
      (fun x => PcStart w T x /\ (lg 0).pc = 0 /\ (forall s, s < T -> InP lg P w s) /\ (x 9).length <= J)
      (fun y => UPre w T 0 y) (Valid lg P w T) (Q * T + 1) := by
  refine ⟨fun x hx hV => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N, y, bN, R, hU, _⟩ := Found.Pnp1066.pc_accB (h := h) (hk := hk) (hk2 := hk2) (hV := hV) (h0 := hx.2.1)
      (x := x) (hS := hx.1) (Q := Q) (J := J) (hQ := hQ) (hJ := hx.2.2.2)
    exact ⟨N, y, bN, R, hU⟩
  · cases log_cases lg P w T with
    | inl hv => exact absurd hv hn
    | inr hF =>
      cases hF with
      | inl h1 =>
        obtain ⟨s0, hs0, _, hni⟩ := h1
        exact absurd (hx.2.2.1 s0 hs0) hni
      | inr h2 =>
        obtain ⟨s0, hs1, hV1, hI1, hnt⟩ := h2
        obtain ⟨_, _, _, _, _, _, _, hpc1⟩ := hI1
        exact pc_rejB (h := h) (hk := hk) (hk2 := hk2) (s0 := s0) (h0 := hx.2.1) (hV := hV1) (hT0 := hs1) (hpc1 := hpc1)
          (hbad := bad_of_not_tr lg P s0 hnt) (x := x) (hS := hx.1) (Q := Q) (J := J) (hQ := hQ) (hQ2 := hQ2)
          (hJ := hx.2.2.2)

end

end Found.Pnp1070

#print axioms Found.Pnp1070.pc_rejB
#print axioms Found.Pnp1070.pc_specB
