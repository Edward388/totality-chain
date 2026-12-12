/-
  T330 piece 910. found/Pnp910 -- the universal verifier is correct (route (a)-2, route R1: a
  machine that, given a log string s and effects ef, reaches Acc exactly when the three stages of
  run_iff_passes, Pnp829, hold (as Pnp909.verify_iff gives for the assembled check) accepts some
  (s, ef) exactly when the simulated run accepts).

  For any predicate Mac on (s, ef) equivalent to the right side of run_iff_passes, the run of p
  for T steps accepts iff Mac holds for some s and ef (univ_iff). With p replaced by its closed
  form (Pnp903) the registers agree at every time (univ_close).
    * univ_iff, univ_close.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp829
import found.Pnp903

namespace Found.Pnp910

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (rep)
open Found.Pnp793 (RegsLt)
open Found.Pnp813 (rdPc)
open Found.Pnp814 (lgOf)
open Found.Pnp817 (wOf)
open Found.Pnp823 (PcLoc)
open Found.Pnp825 (Eff effOf)
open Found.Pnp828 (passE)

theorem univ_iff (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T K : Nat) (hK : RegsLt p K)
    (A : Nat -> (Nat -> List Bool) -> Prop) (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g)
    (Mac : List Bool -> (Nat -> Eff) -> Prop)
    (hM : forall s ef, Mac s ef <-> (rdPc s (wOf p c0) 0 = c0.pc /\
        (forall t, t < T -> PcLoc p s (wOf p c0) t /\ ef t = effOf (inthI p (rdPc s (wOf p c0) t))) /\
        (forall r, r < K -> (passE xs c0.regs (lgOf s (wOf p c0)) ef r T).2 = true) /\
        A (rdPc s (wOf p c0) T) (fun r => rep p c0.regs (lgOf s (wOf p c0)) r T))) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <-> Exists fun s => Exists fun ef => Mac s ef :=
  (Found.Pnp829.run_iff_passes xs p c0 T K hK A hA).trans (Iff.intro
    (fun h => match h with
      | ⟨s, ef, hh⟩ => ⟨s, ef, (hM s ef).2 hh⟩)
    (fun h => match h with
      | ⟨s, ef, hh⟩ => ⟨s, ef, (hM s ef).1 hh⟩))

theorem univ_close (xs : List (List Bool)) (p : List IIns) (T : Nat) (c : Cfg) (i : Nat) :
    (irun xs (Found.Pnp903.close p) T (Cfg.mk (Found.Pnp903.cap p.length c.pc) c.regs)).regs i =
      (irun xs p T c).regs i :=
  (Found.Pnp903.sim_run xs p T c (Cfg.mk (Found.Pnp903.cap p.length c.pc) c.regs) ⟨rfl, fun _ => rfl⟩).2 i

end Found.Pnp910

#print axioms Found.Pnp910.univ_iff
#print axioms Found.Pnp910.univ_close
