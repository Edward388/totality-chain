/-
  T330 piece 829. found/Pnp829 -- the branch form with record-only passes (route (a)-2, route R1:
  Pnp826 with the passes computed by Pnp828).

  For a program reading registers below K, the T-step run accepts exactly when some log string s
  and some effect sequence ef pass: the start pc, at each step t < T the pc check and the effect
  check (each a local branch reading a constant number of records and one instruction), at each
  register r < K the one-stack pass passE (reading only the records), and acceptance
  (run_iff_passes).
    * run_iff_passes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp828

namespace Found.Pnp829

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (rep)
open Found.Pnp793 (RegsLt)
open Found.Pnp813 (rdPc)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf)
open Found.Pnp823 (PcLoc)
open Found.Pnp825 (effOf)
open Found.Pnp826 (run_iff_effects)
open Found.Pnp828 (passE passE_iff)

theorem run_iff_passes (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T K : Nat) (hK : RegsLt p K)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      Exists fun s => Exists fun ef => rdPc s (wOf p c0) 0 = c0.pc /\
        (forall t, t < T -> PcLoc p s (wOf p c0) t /\ ef t = effOf (inthI p (rdPc s (wOf p c0) t))) /\
        (forall r, r < K -> (passE xs c0.regs (lgOf s (wOf p c0)) ef r T).2 = true) /\
        A (rdPc s (wOf p c0) T) (fun r => rep p c0.regs (lgOf s (wOf p c0)) r T) :=
  (run_iff_effects xs p c0 T K hK A hA).trans (Iff.intro
    (fun h => match h with
      | ⟨s, ef, h0, hl, hr, ha⟩ => ⟨s, ef, h0, hl, fun r hr' => (passE_iff xs c0 _ ef T r).2 (hr r hr'), ha⟩)
    (fun h => match h with
      | ⟨s, ef, h0, hl, hr, ha⟩ => ⟨s, ef, h0, hl, fun r hr' => (passE_iff xs c0 _ ef T r).1 (hr r hr'), ha⟩))

end Found.Pnp829

#print axioms Found.Pnp829.run_iff_passes
