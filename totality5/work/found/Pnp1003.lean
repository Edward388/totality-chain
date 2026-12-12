/-
  T330 piece 1003. found/Pnp1003 -- soundness of the universal check (route (a)-2, route R1: when
  the conditions checked by univ_spec (Pnp1000) hold for a decoded log lg of a closed program P,
  the register machine P started at pc 0 with empty registers is at pc H after T' steps; the log
  with the free outcomes set to none (Pnp1002) is a witness for run_iff_passes (Pnp829)).

  nextPc_fix: the next pc is the same after fixOut. last_drop: a last step whose effect reads no
  register does not change the flag of a pass. univ_sound: in-program records, last pc H with
  inthI P H = some (jmp H), first pc 0, valid transitions and all register passes give
  (irun xsim P T' c0).pc = H, for w = wOf P c0 and c0 = (0, empty registers).
    * nextPc_fix, last_drop, univ_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1002
import found.Pnp829
import found.Pnp813

namespace Found.Pnp1003

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp790 (regOf)
open Found.Pnp793 (RegsLt)
open Found.Pnp795 (encLog)
open Found.Pnp813 (rdPc rdOut rdPc_log rdOut_log)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf)
open Found.Pnp825 (Eff effOf regE effStep)
open Found.Pnp828 (stepE passE)
open Found.Pnp885 (Valid)
open Found.Pnp961 (InP)
open Found.Pnp1000 (efP)
open Found.Pnp1002 (fixOut fixO fix_out passE_fix passE_congr)

theorem nextPc_fix (pc : Nat) (o : Option Bool) : forall ins : Option IIns,
    nextPc pc (fixOut o (regOf ins)) ins = nextPc pc o ins
  | none => rfl
  | some (.base (.push _ _)) => rfl
  | some (.base (.jmp _)) => rfl
  | some (.base (.pop _ _ _ _)) => rfl
  | some (.rdx _ _ _ _ _) => rfl

theorem last_drop (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef : Nat -> Eff) (r T : Nat)
    (h : regE (ef T) = none) : (passE xs x0 lg ef r (T + 1)).2 = (passE xs x0 lg ef r T).2 := by
  show (match passE xs x0 lg ef r T with
    | (s, f) => (effStep r s (ef T), f && stepE xs lg ef r T s)).2 = _
  cases passE xs x0 lg ef r T with
  | mk s f =>
    show (f && stepE xs lg ef r T s) = f
    unfold stepE
    rw [h]
    cases f with
    | true => rfl
    | false => rfl

theorem univ_sound (xsim : List (List Bool)) (P : List IIns) (H K : Nat) (hH : inthI P H = some (.base (.jmp H)))
    (hK : RegsLt P K) (w : Nat) (hw : w = wOf P (Cfg.mk 0 (fun _ => []))) (lg : Nat -> Ev) (T' : Nat)
    (hI : forall u, u < T' + 1 -> InP lg P w u) (hL : (lg T').pc = H) (h0 : (lg 0).pc = 0)
    (hV : Valid lg P w (T' + 1))
    (hR : forall r, r < K -> (passE xsim (fun _ => []) lg (efP P lg) r (T' + 1)).2 = true) :
    (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H := by
  have hpc : forall t, t < T' + 1 -> (fixO P lg t).pc <= w := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, hlt⟩ := hI t ht
    exact Nat.le_of_lt hlt
  have rP : forall t, t < T' + 1 -> rdPc (encLog w (fixO P lg) (T' + 1)) w t = (lg t).pc :=
    fun t ht => rdPc_log w (fixO P lg) (T' + 1) t ht (hpc t ht)
  have rO : forall t, t < T' + 1 -> rdOut (encLog w (fixO P lg) (T' + 1)) w t = (fixO P lg t).out :=
    fun t ht => rdOut_log w (fixO P lg) (T' + 1) t ht
  subst hw
  refine (Found.Pnp829.run_iff_passes xsim P (Cfg.mk 0 (fun _ => [])) T' K hK (fun pc _ => pc = H)
    (fun _ _ _ _ h => h)).2 ⟨encLog (wOf P (Cfg.mk 0 (fun _ => []))) (fixO P lg) (T' + 1), efP P lg, ?_, ?_, ?_, ?_⟩
  · rw [rP 0 (Nat.zero_lt_succ T')]
    exact h0
  · intro t ht
    have ht1 : t < T' + 1 := Nat.lt_succ_of_lt ht
    obtain ⟨p1, ins, p2, _, eP, epc, _, _, hn⟩ := hV t ht1
    have he : inthI P (lg t).pc = some ins := by rw [epc, eP]; exact Found.Pnp969.inth_at p1 ins p2
    refine ⟨⟨?_, fun hr => ?_⟩, ?_⟩
    · rw [rP (t + 1) (Nat.succ_lt_succ ht), rP t ht1, rO t ht1]
      show (lg (t + 1)).pc = nextPc (lg t).pc (fixOut (lg t).out (regOf (inthI P (lg t).pc))) (inthI P (lg t).pc)
      rw [nextPc_fix, he]
      exact hn (Nat.succ_lt_succ ht)
    · rw [rP t ht1] at hr
      rw [rO t ht1]
      exact fix_out P lg t hr
    · show effOf (inthI P (lg t).pc) = _
      rw [rP t ht1]
  · intro r hr
    have h1 := hR r hr
    have hreg : regE (efP P lg T') = none := by
      show regE (effOf (inthI P (lg T').pc)) = none
      rw [hL, hH]
      rfl
    rw [last_drop xsim (fun _ => []) lg (efP P lg) r T' hreg, passE_fix xsim (fun _ => []) P lg r T'] at h1
    rw [passE_congr xsim (fun _ => []) (fixO P lg) (lgOf (encLog (wOf P (Cfg.mk 0 (fun _ => []))) (fixO P lg) (T' + 1)) (wOf P (Cfg.mk 0 (fun _ => [])))) (efP P lg) r T' (fun t ht => Or.inr (rO t (Nat.lt_succ_of_lt ht)).symm)] at h1
    exact h1
  · show rdPc _ _ T' = H
    rw [rP T' (Nat.lt_succ_self T')]
    exact hL

end Found.Pnp1003

#print axioms Found.Pnp1003.nextPc_fix
#print axioms Found.Pnp1003.last_drop
#print axioms Found.Pnp1003.univ_sound
