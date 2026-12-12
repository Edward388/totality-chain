/-
  T330 piece 793. found/Pnp793 -- finitely many passes (route (a)-2, route R1: a program reads
  only registers below some K, so k passes suffice).

  RegsLt p K: every register an instruction of p reads is below K. Then the check for a register
  r >= K holds vacuously (regOK_big), and the log check is the pc check together with the passes
  for r < K (log_fin), each pass computed by Pnp792.passR. With Pnp787 the acceptance of a run of
  T steps is: every log that passes the pc check and the K register passes is accepted (or: some
  such log is accepted), K depending only on the program.
    * RegsLt, regOK_big, log_fin, run_all_passes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp792
import found.Pnp787

namespace Found.Pnp793

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI irun)
open Found.Pnp786 (Ev rep LogOK)
open Found.Pnp787 (run_iff_all)
open Found.Pnp790 (regOf PcOK RegOK log_split)
open Found.Pnp792 (passR passR_iff)

def RegsLt (p : List IIns) (K : Nat) : Prop := forall n r, regOf (inthI p n) = some r -> r < K

theorem regOK_big (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T K r : Nat)
    (hK : RegsLt p K) (hr : K <= r) : RegOK xs p c0 lg T r :=
  fun _ _ he => absurd (hK _ r he) (Nat.not_lt_of_le hr)

theorem log_fin (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (lg : Nat -> Ev) (T K : Nat)
    (hK : RegsLt p K) :
    LogOK xs p c0 lg T <-> PcOK p c0 lg T /\ forall r, r < K -> (passR xs p c0.regs lg r T).2 = true :=
  (log_split xs p c0 lg T).trans (Iff.intro
    (fun h => And.intro h.1 (fun r _ => (passR_iff xs p c0 lg T r).2 (h.2 r)))
    (fun h => And.intro h.1 (fun r => match Nat.lt_or_ge r K with
      | Or.inl hl => (passR_iff xs p c0 lg T r).1 (h.2 r hl)
      | Or.inr hg => regOK_big xs p c0 lg T K r hK hg)))

/-- Acceptance through every log that passes the pc check and the K passes. -/
theorem run_all_passes (xs : List (List Bool)) (p : List IIns) (c0 : Cfg) (T K : Nat) (hK : RegsLt p K)
    (A : Nat -> (Nat -> List Bool) -> Prop)
    (hA : forall pc f g, (forall r, f r = g r) -> A pc f -> A pc g) :
    A (irun xs p T c0).pc (irun xs p T c0).regs <->
      forall lg, PcOK p c0 lg T -> (forall r, r < K -> (passR xs p c0.regs lg r T).2 = true) ->
        A (lg T).pc (fun r => rep p c0.regs lg r T) :=
  (run_iff_all xs p c0 T A hA).trans (Iff.intro
    (fun h lg h1 h2 => h lg ((log_fin xs p c0 lg T K hK).2 (And.intro h1 h2)))
    (fun h lg hok => match (log_fin xs p c0 lg T K hK).1 hok with
      | ⟨h1, h2⟩ => h lg h1 h2))

end Found.Pnp793

#print axioms Found.Pnp793.regOK_big
#print axioms Found.Pnp793.log_fin
#print axioms Found.Pnp793.run_all_passes
