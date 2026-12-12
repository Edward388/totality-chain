/-
  T330 piece 978. found/Pnp978 -- the pc stage as a checking stage (route (a)-2, route R1: after
  the range stage every record is at a place of the program; then the pc stage of Pnp937 reaches
  the register stage when the log is Valid and reaches no otherwise, which is the form StageSpec of
  Pnp970; the first wrong transition comes from Pnp961 and the split at a place is unique).

  bad_of_not_tr: at a record at a place, a failed TrOk refutes the next pc for every split.
  pc_spec: from PcStart with record 0 at pc 0 and every record below T at a place, the pc stage
  is a StageSpec with condition Valid lg P w T, exit Done, Bad place no.
    * bad_of_not_tr, pc_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp937
import found.Pnp961
import found.Pnp970

namespace Found.Pnp978

open Found.Pnp774 (IIns)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp885 (LoopAt Valid)
open Found.Pnp927 (cs20)
open Found.Pnp933 (UPre)
open Found.Pnp937 (PcStart pc_acc pc_rej)
open Found.Pnp961 (InP TrOk Fails log_cases app_cons_inj)
open Found.Pnp970 (StageSpec)

theorem bad_of_not_tr (lg : Nat -> Ev) (P : List IIns) (s : Nat) (hn : TrOk lg P s -> False) :
    forall (p1 : List IIns) (ins : IIns) (p2 : List IIns), P = p1 ++ ins :: p2 -> (lg s).pc = p1.length ->
      (lg (s + 1)).pc = nextPc (lg s).pc (lg s).out (some ins) -> False := fun p1 ins p2 hP hl he =>
  hn (fun q1 b q2 hQ hl2 => by
    have ab : ins = b := app_cons_inj p1 q1 ins b p2 q2 (hP.symm.trans hQ) (hl.symm.trans hl2)
    rw [← ab]; exact he)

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
theorem pc_spec :
    StageSpec xs q o Done no (fun x => PcStart w T x /\ (lg 0).pc = 0 /\ forall s, s < T -> InP lg P w s)
      (fun y => UPre w T 0 y) (Valid lg P w T) := by
  refine ⟨fun x hx hV => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N, y, R, hU, _⟩ := pc_acc (h := h) (hk := hk) (hk2 := hk2) (hV := hV) (h0 := hx.2.1) (x := x) (hS := hx.1)
    exact ⟨N, y, R, hU⟩
  · cases log_cases lg P w T with
    | inl hv => exact absurd hv hn
    | inr hF =>
      cases hF with
      | inl h1 =>
        obtain ⟨s0, hs0, _, hni⟩ := h1
        exact absurd (hx.2.2 s0 hs0) hni
      | inr h2 =>
        obtain ⟨s0, hs1, hV1, hI1, hnt⟩ := h2
        obtain ⟨_, _, _, _, _, _, _, hpc1⟩ := hI1
        exact pc_rej (h := h) (hk := hk) (hk2 := hk2) (s0 := s0) (h0 := hx.2.1) (hV := hV1) (hT0 := hs1) (hpc1 := hpc1)
          (hbad := bad_of_not_tr lg P s0 hnt) (x := x) (hS := hx.1)

end

end Found.Pnp978

#print axioms Found.Pnp978.bad_of_not_tr
#print axioms Found.Pnp978.pc_spec
