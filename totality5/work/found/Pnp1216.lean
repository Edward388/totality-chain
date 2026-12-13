/-
  T330 piece 1216. found/Pnp1216 -- the record check with any register-free last instruction (route
  (a)-2, PNP_MAP note 91 progress 21, step (v-3), fix B: soundness (Pnp1003), completeness (Pnp1006,
  Pnp1009) and the equivalence uc_iff of the universal record check used the self-jump at H only to
  know that the instruction at H reads no register; the same proofs go through for any instruction iH
  at H with regE (effOf iH) = none (a push or a jump), so H can be a pc that the program passes through
  (univ_soundF, univ_completeF, uc_completeF, uc_iffF)).

  univ_soundF, univ_completeF, uc_completeF, uc_iffF.
    * univ_soundF, univ_completeF, uc_completeF, uc_iffF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1009

namespace Found.Pnp1216

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp790 (regOf)
open Found.Pnp793 (RegsLt)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp805 (nthS)
open Found.Pnp813 (rdPc rdOut rdPc_log rdOut_log)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf sumT)
open Found.Pnp825 (Eff effOf regE effStep)
open Found.Pnp828 (stepE passE)
open Found.Pnp885 (Valid)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP)
open Found.Pnp1000 (efP)
open Found.Pnp1002 (fixO fixOut fix_out fix_pc)
open Found.Pnp1008 (UC decL_log)
open Found.Pnp1009 (inP_congr valid_congr passE_agree)

theorem univ_soundF (xsim : List (List Bool)) (P : List IIns) (H K : Nat) (iH : IIns) (hH : inthI P H = some iH) (hF : regE (effOf (some iH)) = none)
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
      rw [Found.Pnp1003.nextPc_fix, he]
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
      exact hF
    rw [Found.Pnp1003.last_drop xsim (fun _ => []) lg (efP P lg) r T' hreg, Found.Pnp1002.passE_fix xsim (fun _ => []) P lg r T'] at h1
    rw [Found.Pnp1002.passE_congr xsim (fun _ => []) (fixO P lg) (lgOf (encLog (wOf P (Cfg.mk 0 (fun _ => []))) (fixO P lg) (T' + 1)) (wOf P (Cfg.mk 0 (fun _ => [])))) (efP P lg) r T' (fun t ht => Or.inr (rO t (Nat.lt_succ_of_lt ht)).symm)] at h1
    exact h1
  · show rdPc _ _ T' = H
    rw [rP T' (Nat.lt_succ_self T')]
    exact hL

theorem univ_completeF (xsim : List (List Bool)) (P : List IIns) (H K : Nat) (iH : IIns) (hH : inthI P H = some iH) (hF : regE (effOf (some iH)) = none)
    (hK : RegsLt P K) (w : Nat) (hw : w = wOf P (Cfg.mk 0 (fun _ => []))) (T' : Nat)
    (hrun : (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H) :
    Exists fun lg : Nat -> Ev => (forall u, u < T' + 1 -> InP lg P w u) /\ (lg T').pc = H /\ (lg 0).pc = 0 /\
      Valid lg P w (T' + 1) /\ forall r, r < K -> (passE xsim (fun _ => []) lg (efP P lg) r (T' + 1)).2 = true := by
  subst hw
  obtain ⟨s, ef, h0, hl, hr, hA⟩ := (Found.Pnp829.run_iff_passes xsim P (Cfg.mk 0 (fun _ => [])) T' K hK
    (fun pc _ => pc = H) (fun _ _ _ _ h => h)).1 hrun
  have hA' : rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) T' = H := hA
  have hn : forall t, t < T' -> rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) (t + 1) =
      nextPc (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) t) (rdOut s (wOf P (Cfg.mk 0 (fun _ => []))) t)
        (inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) t)) := fun t ht => (hl t ht).1.1
  have hT : inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) T') = some iH := by rw [hA']; exact hH
  have dec : forall u, u < T' + 1 -> Exists fun p1 : List IIns => Exists fun ins : IIns => Exists fun p2 : List IIns =>
      Exists fun mm : Nat => P = p1 ++ ins :: p2 /\ rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u = p1.length /\
        wOf P (Cfg.mk 0 (fun _ => [])) = rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u + mm /\
        rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u < wOf P (Cfg.mk 0 (fun _ => [])) /\
        inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u) = some ins := fun u hu => by
    obtain ⟨i, hi⟩ := Found.Pnp1005.in_prog P _ _ T' hn _ hT u (Nat.le_of_lt_succ hu)
    obtain ⟨p1, p2, eP, el⟩ := Found.Pnp961.inth_split P _ i hi
    have hlt : rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u < wOf P (Cfg.mk 0 (fun _ => [])) :=
      Nat.lt_of_lt_of_le (Found.Pnp817.inth_lt P _ i hi) (Found.Pnp1006.w_ge P)
    obtain ⟨mm, em⟩ := Found.Pnp765.le_ex _ _ (Nat.le_of_lt hlt)
    exact ⟨p1, i, p2, mm, eP, el.symm, em, hlt, hi⟩
  refine ⟨lgOf s (wOf P (Cfg.mk 0 (fun _ => []))), fun u hu => ?_, hA', h0, fun u hu => ?_, fun r hr' => ?_⟩
  · obtain ⟨p1, ins, p2, mm, eP, epc, em, hlt, _⟩ := dec u hu
    exact ⟨p1, ins, p2, mm, eP, epc, em, hlt⟩
  · obtain ⟨p1, ins, p2, mm, eP, epc, em, hlt, hi⟩ := dec u hu
    refine ⟨p1, ins, p2, mm, eP, epc, em, hlt, fun hs => ?_⟩
    have h1 := hn u (Nat.lt_of_succ_lt_succ hs)
    rw [hi] at h1
    exact h1
  · have h1 := hr r hr'
    have hreg : regE (efP P (lgOf s (wOf P (Cfg.mk 0 (fun _ => [])))) T') = none := by
      show regE (effOf (inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) T'))) = none
      rw [hT]
      exact hF
    rw [Found.Pnp1003.last_drop xsim (fun _ => []) _ _ r T' hreg]
    rw [Found.Pnp1005.passE_efc xsim (fun _ => []) _ ef (efP P (lgOf s (wOf P (Cfg.mk 0 (fun _ => []))))) r T'
      (fun t ht => (hl t ht).2)] at h1
    exact h1

theorem uc_completeF (xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns)
    (iH : IIns) (hH : inthI P H = some iH) (hF : regE (effOf (some iH)) = none) (hK : RegsLt P K) (hw : w = wOf P (Cfg.mk 0 (fun _ => [])))
    (hrun : (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H) :
    Exists fun lg : Nat -> Ev => forall xs : List (List Bool), nthS xs k = some (encLog w lg (T' + 1)) ->
      UC xs xsim k w T' H K P (encLog w lg (T' + 1)) := by
  obtain ⟨lg, hI, hL, h0, hV, hR⟩ := univ_completeF xsim P H K iH hH hF hK w hw T' hrun
  have hp : forall t, t < T' + 1 -> (lg t).pc <= w := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, hlt⟩ := hI t ht
    exact Nat.le_of_lt hlt
  have ag : forall t, t < T' + 1 -> decL w (encLog w lg (T' + 1)) t = lg t :=
    fun t ht => decL_log w lg (T' + 1) t ht (hp t ht)
  refine ⟨lg, fun xs hk => ⟨⟨⟨⟨⟨len_encLog w lg (T' + 1), Found.Pnp973.log_recG xs k w lg (T' + 1) hk hp⟩,
    fun u hu => inP_congr _ lg P w u (ag u hu) (hI u hu)⟩, ?_⟩, ?_, valid_congr _ lg P w (T' + 1) ag hV⟩, fun r hr => ?_⟩⟩
  · rw [ag T' (Nat.lt_succ_self T')]; exact hL
  · rw [ag 0 (Nat.zero_lt_succ T')]; exact h0
  · rw [passE_agree xsim (fun _ => []) _ lg P r (T' + 1) ag]
    exact hR r hr

theorem uc_iffF (xs xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns)
    (iH : IIns) (hH : inthI P H = some iH) (hF : regE (effOf (some iH)) = none) (hK : RegsLt P K) (hw : w = wOf P (Cfg.mk 0 (fun _ => []))) :
    ((Exists fun s => nthS xs k = some s /\ UC xs xsim k w T' H K P s) ->
      (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H) /\
    ((irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H ->
      Exists fun s : List Bool => forall ys : List (List Bool), nthS ys k = some s -> UC ys xsim k w T' H K P s) :=
  ⟨fun h => match h with
    | ⟨s, _, hu⟩ => univ_soundF xsim P H K iH hH hF hK w hw (decL w s) T' hu.1.1.1.2 hu.1.1.2 hu.1.2.1 hu.1.2.2 hu.2,
   fun hrun => match uc_completeF xsim k w T' H K P iH hH hF hK hw hrun with
    | ⟨lg, hl⟩ => ⟨encLog w lg (T' + 1), hl⟩⟩

end Found.Pnp1216

#print axioms Found.Pnp1216.univ_soundF
#print axioms Found.Pnp1216.univ_completeF
#print axioms Found.Pnp1216.uc_completeF
#print axioms Found.Pnp1216.uc_iffF
