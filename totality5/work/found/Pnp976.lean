/-
  T330 piece 976. found/Pnp976 -- the register stage as a checking stage (route (a)-2, route R1:
  Pnp934 in the form StageSpec of Pnp970; the condition is that every register pass below K
  succeeds, and its failure gives a failing register by a first-failure search over Booleans).

  bool_dec: a Boolean equation is decided. some_false: if not every flag below K is true, some
  flag below K is false. reg_spec: from UPre w T 0 with K ones in register 25 the register stage
  reaches o3 with UPre w T K when every pass below K succeeds, and bad otherwise.
    * bool_dec, some_false, reg_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp934
import found.Pnp967
import found.Pnp970

namespace Found.Pnp976

open Found.Pnp774 (IIns)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp825 (Eff)
open Found.Pnp828 (passE)
open Found.Pnp931 (PcOk)
open Found.Pnp933 (UPre)
open Found.Pnp934 (RegStageAt rstage_acc rstage_rej)
open Found.Pnp970 (StageSpec)

theorem bool_dec (b : Bool) : b = true \/ (b = true -> False) := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr (fun e => Bool.noConfusion e)

theorem some_false (g : Nat -> Bool) (K : Nat) (hn : (forall r, r < K -> g r = true) -> False) :
    Exists fun r => r < K /\ g r = false := by
  cases Found.Pnp967.all_or_first (fun r => g r = true) (fun r => bool_dec (g r)) K with
  | inl h => exact absurd h hn
  | inr h =>
    obtain ⟨t0, ht0, hf, _⟩ := h
    refine ⟨t0, ht0, ?_⟩
    cases e : g t0 with
    | false => rfl
    | true => exact absurd e hf

theorem reg_spec (xs xsim : List (List Bool)) (q : List IIns) (o2 o3 o kL kP f Z O0 F T1 eF eT X : Nat)
    (E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done : Nat)
    (h : RegStageAt q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT ok bad
      yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done)
    (w : Nat) (lg : Nat -> Ev) (ef : Nat -> Eff) (T K : Nat)
    (hkL : nthS xs kL = some (encLog w lg T)) (hP : PcOk xs xsim kP ku0 ku1 ku2 kuN w lg ef T) :
    StageSpec xs q o2 o3 bad (fun x => UPre w T 0 x /\ x 25 = trs K) (UPre w T K)
      (forall r, r < K -> (passE xsim (fun _ => []) lg ef r T).2 = true) :=
  ⟨fun x hx hf => rstage_acc xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
      PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP x hx.1 hx.2 hf,
    fun x hx hn => rstage_rej xs xsim q o2 o3 o kL kP f Z O0 F T1 eF eT X E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
      PdF PdT ok bad yF nF yT nT yP nP eP zP wP yR nR ku0 ku1 ku2 kuN dc0 dc1 dc2 dcN dE0 d00 d10 dE1 d01 d11 dE2 d02 d12 dEN d0N d1N Done h w lg ef T K hkL hP x hx.1 hx.2
      (some_false (fun r => (passE xsim (fun _ => []) lg ef r T).2) K hn)⟩

end Found.Pnp976

#print axioms Found.Pnp976.bool_dec
#print axioms Found.Pnp976.some_false
#print axioms Found.Pnp976.reg_spec
