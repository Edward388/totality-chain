/-
  T330 piece 1006. found/Pnp1006 -- completeness of the universal check, and the two directions
  together (route (a)-2, route R1: if the closed program P run from pc 0 with empty registers is
  at pc H after T' steps, the log read off a witness of run_iff_passes (Pnp829) meets every
  condition checked by univ_spec (Pnp1000); with univ_sound (Pnp1003) the checked conditions on
  some log are equivalent to the run reaching H).

  univ_complete: the run at H gives a log lg with records in the program, last pc H, first pc 0,
  valid transitions and all register passes. univ_iff: the run is at H after T' steps iff some log
  meets these conditions.
    * w_ge, univ_complete, univ_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1005

namespace Found.Pnp1006

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp793 (RegsLt)
open Found.Pnp813 (rdPc rdOut)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf sumT)
open Found.Pnp825 (Eff effOf regE)
open Found.Pnp828 (passE)
open Found.Pnp885 (Valid)
open Found.Pnp961 (InP)
open Found.Pnp1000 (efP)

theorem w_ge (P : List IIns) : P.length <= wOf P (Cfg.mk 0 (fun _ => [])) :=
  Nat.le_trans (Nat.le_add_right P.length (sumT P)) (Nat.le_add_right _ 0)

theorem univ_complete (xsim : List (List Bool)) (P : List IIns) (H K : Nat) (hH : inthI P H = some (.base (.jmp H)))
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
  have hT : inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) T') = some (.base (.jmp H)) := by rw [hA']; exact hH
  have dec : forall u, u < T' + 1 -> Exists fun p1 : List IIns => Exists fun ins : IIns => Exists fun p2 : List IIns =>
      Exists fun mm : Nat => P = p1 ++ ins :: p2 /\ rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u = p1.length /\
        wOf P (Cfg.mk 0 (fun _ => [])) = rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u + mm /\
        rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u < wOf P (Cfg.mk 0 (fun _ => [])) /\
        inthI P (rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u) = some ins := fun u hu => by
    obtain ⟨i, hi⟩ := Found.Pnp1005.in_prog P _ _ T' hn _ hT u (Nat.le_of_lt_succ hu)
    obtain ⟨p1, p2, eP, el⟩ := Found.Pnp961.inth_split P _ i hi
    have hlt : rdPc s (wOf P (Cfg.mk 0 (fun _ => []))) u < wOf P (Cfg.mk 0 (fun _ => [])) :=
      Nat.lt_of_lt_of_le (Found.Pnp817.inth_lt P _ i hi) (w_ge P)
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
      rfl
    rw [Found.Pnp1003.last_drop xsim (fun _ => []) _ _ r T' hreg]
    rw [Found.Pnp1005.passE_efc xsim (fun _ => []) _ ef (efP P (lgOf s (wOf P (Cfg.mk 0 (fun _ => []))))) r T'
      (fun t ht => (hl t ht).2)] at h1
    exact h1

theorem univ_iff (xsim : List (List Bool)) (P : List IIns) (H K : Nat) (hH : inthI P H = some (.base (.jmp H)))
    (hK : RegsLt P K) (w : Nat) (hw : w = wOf P (Cfg.mk 0 (fun _ => []))) (T' : Nat) :
    (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H <->
    Exists fun lg : Nat -> Ev => (forall u, u < T' + 1 -> InP lg P w u) /\ (lg T').pc = H /\ (lg 0).pc = 0 /\
      Valid lg P w (T' + 1) /\ forall r, r < K -> (passE xsim (fun _ => []) lg (efP P lg) r (T' + 1)).2 = true :=
  ⟨univ_complete xsim P H K hH hK w hw T', fun h => match h with
    | ⟨lg, hI, hL, h0, hV, hR⟩ => Found.Pnp1003.univ_sound xsim P H K hH hK w hw lg T' hI hL h0 hV hR⟩

end Found.Pnp1006

#print axioms Found.Pnp1006.w_ge
#print axioms Found.Pnp1006.univ_complete
#print axioms Found.Pnp1006.univ_iff
