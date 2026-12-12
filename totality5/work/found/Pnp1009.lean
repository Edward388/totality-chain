/-
  T330 piece 1009. found/Pnp1009 -- completeness for strings (route (a)-2, route R1: if the closed
  program P is at H after T' steps, the encoding s of the log given by univ_complete (Pnp1006)
  meets the condition UC (Pnp1008) in every input list that holds s in the log slot; the decoded
  log agrees with the log below T' + 1, and every part of UC only looks below T' + 1).

  inP_congr, valid_congr, passE_agree: InP, Valid and the register passes carry over between logs
  that agree below T. uc_complete: the run at H gives a log whose encoding satisfies UC in every
  list holding it in the log slot. uc_iff: for a list xs holding s in the log slot, if UC holds the
  run is at H; and the run at H gives such an s.
    * inP_congr, valid_congr, passE_agree, uc_complete, uc_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1008

namespace Found.Pnp1009

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev)
open Found.Pnp793 (RegsLt)
open Found.Pnp795 (encLog len_encLog)
open Found.Pnp805 (nthS)
open Found.Pnp817 (wOf)
open Found.Pnp828 (passE)
open Found.Pnp885 (Valid)
open Found.Pnp957 (decL)
open Found.Pnp961 (InP)
open Found.Pnp1000 (efP)
open Found.Pnp1008 (UC decL_log)

theorem inP_congr (D lg : Nat -> Ev) (P : List IIns) (w u : Nat) (e : D u = lg u) (h : InP lg P w u) : InP D P w u := by
  unfold InP
  rw [e]
  exact h

theorem valid_congr (D lg : Nat -> Ev) (P : List IIns) (w T : Nat) (ag : forall t, t < T -> D t = lg t)
    (h : Valid lg P w T) : Valid D P w T := fun s hs => by
  obtain ⟨p1, ins, p2, mm, a, b, c, d, e⟩ := h s hs
  refine ⟨p1, ins, p2, mm, a, ?_, ?_, ?_, fun h1 => ?_⟩
  · rw [ag s hs]; exact b
  · rw [ag s hs]; exact c
  · rw [ag s hs]; exact d
  · rw [ag (s + 1) h1, ag s hs]; exact e h1

theorem passE_agree (xs : List (List Bool)) (x0 : Nat -> List Bool) (D lg : Nat -> Ev) (P : List IIns) (r T : Nat)
    (ag : forall t, t < T -> D t = lg t) : passE xs x0 D (efP P D) r T = passE xs x0 lg (efP P lg) r T := by
  rw [Found.Pnp1002.passE_congr xs x0 D lg (efP P D) r T (fun t ht => Or.inr (by rw [ag t ht]))]
  exact Found.Pnp1005.passE_efc xs x0 lg (efP P D) (efP P lg) r T (fun t ht => by
    show Found.Pnp825.effOf (inthI P (D t).pc) = Found.Pnp825.effOf (inthI P (lg t).pc)
    rw [ag t ht])

theorem uc_complete (xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns)
    (hH : inthI P H = some (.base (.jmp H))) (hK : RegsLt P K) (hw : w = wOf P (Cfg.mk 0 (fun _ => [])))
    (hrun : (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H) :
    Exists fun lg : Nat -> Ev => forall xs : List (List Bool), nthS xs k = some (encLog w lg (T' + 1)) ->
      UC xs xsim k w T' H K P (encLog w lg (T' + 1)) := by
  obtain ⟨lg, hI, hL, h0, hV, hR⟩ := Found.Pnp1006.univ_complete xsim P H K hH hK w hw T' hrun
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

theorem uc_iff (xs xsim : List (List Bool)) (k w T' H K : Nat) (P : List IIns)
    (hH : inthI P H = some (.base (.jmp H))) (hK : RegsLt P K) (hw : w = wOf P (Cfg.mk 0 (fun _ => []))) :
    ((Exists fun s => nthS xs k = some s /\ UC xs xsim k w T' H K P s) ->
      (irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H) /\
    ((irun xsim P T' (Cfg.mk 0 (fun _ => []))).pc = H ->
      Exists fun s : List Bool => forall ys : List (List Bool), nthS ys k = some s -> UC ys xsim k w T' H K P s) :=
  ⟨fun h => match h with
    | ⟨s, _, hu⟩ => Found.Pnp1008.uc_sound xs xsim k w T' H K P s hH hK hw hu,
   fun hrun => match uc_complete xsim k w T' H K P hH hK hw hrun with
    | ⟨lg, hl⟩ => ⟨encLog w lg (T' + 1), hl⟩⟩

end Found.Pnp1009

#print axioms Found.Pnp1009.inP_congr
#print axioms Found.Pnp1009.valid_congr
#print axioms Found.Pnp1009.passE_agree
#print axioms Found.Pnp1009.uc_complete
#print axioms Found.Pnp1009.uc_iff
