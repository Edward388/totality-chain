/-
  T330 piece 826. found/Pnp826 -- the register check on guessed effects (route (a)-2, route R1: a
  register pass that reads only the records).

  RegOKE c0 lg ef T r: at every step t < T whose guessed effect is decided by register r, the
  logged outcome is the outcome predicted from register r replayed along the guessed effects.
  If the guessed effects are those of the program at the logged pcs (EffOK), it is the register
  check RegOK of Pnp790 (regoke_iff). With Pnp823 the run accepts exactly when some string and some
  effect sequence pass: the start pc, at each step the pc check and the effect check (local
  branches), at each register r < K the effect-based pass, and acceptance (run_iff_effects).
    * EffOK, RegOKE; regoke_iff, run_iff_effects.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp825
import found.Pnp823

namespace Found.Pnp826

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev rep)
open Found.Pnp790 (regOf outR RegOK)
open Found.Pnp792 (passR passR_iff)
open Found.Pnp793 (RegsLt)
open Found.Pnp813 (rdPc)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf)
open Found.Pnp823 (PcLoc run_iff_branches)
open Found.Pnp825 (Eff effOf repE regE outE repE_rep regE_effOf outE_effOf)

def EffOK (p : List IIns) (lg : Nat -> Ev) (ef : Nat -> Eff) (T : Nat) : Prop :=
  forall t, t < T -> ef t = effOf (inthI p (lg t).pc)

def RegOKE (xs : List (List Bool)) (c0 : Cfg) (lg : Nat -> Ev) (ef : Nat -> Eff) (T r : Nat) : Prop :=
  forall t, t < T -> regE (ef t) = some r -> (lg t).out = outE xs (repE c0.regs ef r t) (ef t)

theorem regoke_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (ef : Nat -> Eff) (T r : Nat)
    (he : EffOK p lg ef T) : RegOKE xs c0 lg ef T r <-> RegOK xs p c0 lg T r := by
  have R : forall t, t < T -> repE c0.regs ef r t = rep p c0.regs lg r t := fun t ht =>
    repE_rep p c0.regs lg ef r t (fun u hu => he u (Nat.lt_trans hu ht))
  refine Iff.intro (fun h t ht hr => ?_) (fun h t ht hr => ?_)
  · have hr' : regE (ef t) = some r := by rw [he t ht, regE_effOf]; exact hr
    rw [h t ht hr', R t ht, he t ht, outE_effOf]
  · have hr' : regOf (inthI p (lg t).pc) = some r := by rw [← regE_effOf, ← he t ht]; exact hr
    rw [h t ht hr', R t ht, he t ht, outE_effOf]

theorem run_iff_effects (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T K : Nat) (hK : RegsLt p K)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      Exists fun s => Exists fun ef => rdPc s (wOf p c0) 0 = c0.pc /\
        (forall t, t < T -> PcLoc p s (wOf p c0) t /\ ef t = effOf (inthI p (rdPc s (wOf p c0) t))) /\
        (forall r, r < K -> RegOKE xs c0 (lgOf s (wOf p c0)) ef T r) /\
        A (rdPc s (wOf p c0) T) (fun r => rep p c0.regs (lgOf s (wOf p c0)) r T) := by
  refine (run_iff_branches xs p c0 T K hK A hA).trans (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨s, h0, hl, hr, ha⟩ := h
    let ef : Nat -> Eff := fun t => effOf (inthI p (rdPc s (wOf p c0) t))
    have he : EffOK p (lgOf s (wOf p c0)) ef T := fun _ _ => rfl
    exact ⟨s, ef, h0, fun t ht => And.intro (hl t ht) rfl,
      fun r hr' => (regoke_iff xs p c0 _ ef T r he).2 ((passR_iff xs p c0 _ T r).1 (hr r hr')), ha⟩
  · obtain ⟨s, ef, h0, hl, hr, ha⟩ := h
    have he : EffOK p (lgOf s (wOf p c0)) ef T := fun t ht => (hl t ht).2
    exact ⟨s, h0, fun t ht => (hl t ht).1,
      fun r hr' => (passR_iff xs p c0 _ T r).2 ((regoke_iff xs p c0 _ ef T r he).1 (hr r hr')), ha⟩

end Found.Pnp826

#print axioms Found.Pnp826.regoke_iff
#print axioms Found.Pnp826.run_iff_effects
