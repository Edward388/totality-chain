/-
  T330 piece 823. found/Pnp823 -- acceptance as one guessed string checked by independent branches
  (route (a)-2, route R1: the shape of the linear simulator; each branch is a local check at one
  step or one pass over one register, so a universal choice of branch costs one branch).

  PcLoc p s w t is the pc check at step t on the bits of s (rdPc, rdOut of Pnp813). For a program
  reading registers below K, the T-step run accepts exactly when some string s has: the start pc
  right, the pc check at every t < T, the pass for every register r < K, and acceptance read off
  s (run_iff_branches).
    * PcLoc; run_iff_branches.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp816
import found.Pnp817
import found.Pnp793

namespace Found.Pnp823

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev nextPc rep LogOK)
open Found.Pnp790 (regOf PcOK)
open Found.Pnp792 (passR)
open Found.Pnp793 (RegsLt log_fin)
open Found.Pnp813 (rdPc rdOut)
open Found.Pnp814 (lgOf)
open Found.Pnp816 (run_iff_string_ex)
open Found.Pnp817 (wOf pcbound_wOf)

def PcLoc (p : List IIns) (s : List Bool) (w t : Nat) : Prop :=
  rdPc s w (t + 1) = nextPc (rdPc s w t) (rdOut s w t) (inthI p (rdPc s w t)) /\
    (regOf (inthI p (rdPc s w t)) = none -> rdOut s w t = none)

theorem run_iff_branches (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T K : Nat) (hK : RegsLt p K)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      Exists fun s => rdPc s (wOf p c0) 0 = c0.pc /\ (forall t, t < T -> PcLoc p s (wOf p c0) t) /\
        (forall r, r < K -> (passR xs p c0.regs (lgOf s (wOf p c0)) r T).2 = true) /\
        A (rdPc s (wOf p c0) T) (fun r => rep p c0.regs (lgOf s (wOf p c0)) r T) := by
  refine (run_iff_string_ex xs p c0 (wOf p c0) T (pcbound_wOf p c0) A hA).trans (Iff.intro (fun h => ?_) (fun h => ?_))
  · obtain ⟨s, hs, ha⟩ := h
    obtain ⟨hpc, hr⟩ := (log_fin xs p c0 (lgOf s (wOf p c0)) T K hK).1 hs
    exact ⟨s, hpc.1, fun t ht => And.intro (hpc.2.1 t ht) (hpc.2.2 t ht), hr, ha⟩
  · obtain ⟨s, h0, hl, hr, ha⟩ := h
    have hpc : PcOK p c0 (lgOf s (wOf p c0)) T :=
      ⟨h0, fun t ht => (hl t ht).1, fun t ht => (hl t ht).2⟩
    exact ⟨s, (log_fin xs p c0 (lgOf s (wOf p c0)) T K hK).2 (And.intro hpc hr), ha⟩

end Found.Pnp823

#print axioms Found.Pnp823.run_iff_branches
