/-
  T330 piece 787. found/Pnp787 -- the true log and the two quantifier forms of a run (route (a)-2,
  route R1: Santhanam's Lemma 2.1 puts the run log in the last phase, existential or universal).

  The true log of a run records its pc and outcome at every step (tlog); it passes LogOK
  (tlog_ok), and the replay of every register along it is the run's register (rep_tlog). With
  log_run (Pnp786) every checked log agrees with the true one, so for any test A on the pc and
  registers after T steps: A holds on the run iff some checked log passes A, iff every checked
  log passes A (run_iff_ex, run_iff_all). So the deterministic run can be guessed in the last
  phase whichever its quantifier.
    * tlog, runS, tlog_ok, run_iff_ex, run_iff_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp786

namespace Found.Pnp787

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI istep irun)
open Found.Pnp786 (Ev outOf rep LogOK step_ok outOf_congr log_run)

/-- The true log. -/
def tlog (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (t : Nat) : Ev :=
  Ev.mk (irun xs p t c0).pc (outOf xs (irun xs p t c0).regs (inthI p (irun xs p t c0).pc))

theorem runS (xs : List (List Bool)) (p : List IIns) : forall (t : Nat) (c : Cfg),
    irun xs p (t + 1) c = istep xs p (irun xs p t c)
  | 0, _ => rfl
  | t + 1, c => runS xs p t (istep xs p c)

/-- The replay along the true log is the run. -/
theorem rep_tlog (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (r : Nat) :
    forall t, rep p c0.regs (tlog xs p c0) r t = (irun xs p t c0).regs r
  | 0 => rfl
  | t + 1 => by
    rw [runS, (step_ok xs p (irun xs p t c0) _ rfl).2 r, <- rep_tlog xs p c0 r t]
    rfl

theorem tlog_ok (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T : Nat) : LogOK xs p c0 (tlog xs p c0) T := by
  refine And.intro rfl (fun t _ => And.intro ?_ ?_)
  · show (irun xs p (t + 1) c0).pc = _
    rw [runS]
    exact (step_ok xs p (irun xs p t c0) _ rfl).1
  · show outOf xs (irun xs p t c0).regs (inthI p (irun xs p t c0).pc) =
      outOf xs (fun r => rep p c0.regs (tlog xs p c0) r t) (inthI p (irun xs p t c0).pc)
    exact outOf_congr xs _ _ (fun r => (rep_tlog xs p c0 r t).symm) _

/-- A test on the final pc and registers, through some checked log. -/
theorem run_iff_ex (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T : Nat)
    (A : Nat -> (Nat -> List Bool) -> Prop)
    (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      Exists fun lg => LogOK xs p c0 lg T /\ A (lg T).pc (fun r => rep p c0.regs lg r T) :=
  Iff.intro
    (fun h => ⟨tlog xs p c0, tlog_ok xs p c0 T, hA _ _ _ (fun r => (rep_tlog xs p c0 r T).symm) h⟩)
    (fun h => match h with
      | ⟨lg, hok, ha⟩ => by
        have lr := log_run xs p c0 lg T hok T (Nat.le_refl T)
        rw [lr.1]
        exact hA _ _ _ (fun r => (lr.2 r).symm) ha)

/-- The same test, through every checked log. -/
theorem run_iff_all (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T : Nat)
    (A : Nat -> (Nat -> List Bool) -> Prop)
    (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      forall lg, LogOK xs p c0 lg T -> A (lg T).pc (fun r => rep p c0.regs lg r T) :=
  Iff.intro
    (fun h lg hok => by
      have lr := log_run xs p c0 lg T hok T (Nat.le_refl T)
      rw [<- lr.1]
      exact hA _ _ _ (fun r => lr.2 r) h)
    (fun h => hA _ _ _ (fun r => rep_tlog xs p c0 r T) (h (tlog xs p c0) (tlog_ok xs p c0 T)))

end Found.Pnp787

#print axioms Found.Pnp787.runS
#print axioms Found.Pnp787.rep_tlog
#print axioms Found.Pnp787.tlog_ok
#print axioms Found.Pnp787.run_iff_ex
#print axioms Found.Pnp787.run_iff_all
