/-
  T330 piece 398. found/Pnp398 -- a register-machine run on rmTM (direction RM -> TM of
  P_RM = P_TM).

  Every instruction of a register program D whose registers are below R is simulated by one
  (push, jump) or two (pop) Turing steps of rmTM D R (Pnp392, Pnp394). So if the register machine
  runs n steps from pc with every visited pc holding an instruction (Owf4/Pnp68 Inside), then some
  t <= 2 n Turing steps take a configuration simulating (pc, regs) to one simulating the register
  configuration after n steps.
    * insReg, RegOK, pc_lt, dbl_lt, c_bq, c_qq, sim_eqv, sim_one, sim_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp397
import found.Pnp68

namespace Found.Pnp398

open Found.Pnp20 (Ins Cfg nthI upd step run)
open Found.Pnp386 (MC stepM runM run_add)
open Found.Pnp388 (Ph code dbl)
open Found.Pnp390 (mOf rmTM)
open Found.Pnp392 (Sim sim_push)
open Found.Pnp394 (sim_pop1 sim_pop2 sim_jmp)
open Found.Pnp68 (Inside)

/-- The register an instruction uses (0 for a jump). -/
def insReg : Ins -> Nat
  | .push r _ => r
  | .pop r _ _ _ => r
  | .jmp _ => 0

/-- Every instruction of D uses a register below R. -/
def RegOK (D : List Ins) (R : Nat) : Prop :=
  forall pc ins, nthI D pc = some ins -> insReg ins < R

theorem pc_lt : forall (D : List Ins) (pc : Nat) (ins : Ins), nthI D pc = some ins -> pc < D.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: D, pc + 1, ins, h => Nat.succ_lt_succ (pc_lt D pc ins h)

theorem dbl_lt : forall a b : Nat, a < b -> dbl a + 2 <= dbl b
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, b + 1, _ => Nat.le_add_left 2 (dbl b)
  | a + 1, b + 1, h => Nat.add_le_add_right (dbl_lt a b (Nat.lt_of_succ_lt_succ h)) 2

theorem c_bq (D : List Ins) (pc : Nat) (h : pc < D.length) : code (Ph.bq pc) < mOf D := by
  show dbl pc + 2 + 4 <= dbl D.length + 7
  exact Nat.le_trans (Nat.add_le_add_right (dbl_lt pc D.length h) 4)
    (Nat.add_le_add_left (Nat.le_add_right 4 3) (dbl D.length))

theorem c_qq (D : List Ins) (pc : Nat) (h : pc < D.length) : code (Ph.qq pc) < mOf D := by
  show dbl pc + 1 + 5 + 1 <= dbl D.length + 7
  exact Nat.le_trans (Nat.add_le_add_right (dbl_lt pc D.length h) 5)
    (Nat.add_le_add_left (Nat.le_add_right 5 2) (dbl D.length))

/-- Sim depends on the registers pointwise. -/
theorem sim_eqv (D : List Ins) (R : Nat) (c : MC) (pc : Nat) (regs regs' : Nat -> List Bool)
    (hs : Sim D R c pc regs) (h : forall i, regs i = regs' i) : Sim D R c pc regs' :=
  And.intro hs.1 (fun r hr => by
    rw [← h r]
    exact hs.2 r hr)

/-- One register-machine step is one or two Turing steps. -/
theorem sim_one (D : List Ins) (R : Nat) (hok : RegOK D R) (c : MC) (pc : Nat) (regs : Nat -> List Bool)
    (ins : Ins) (hpc : nthI D pc = some ins) (hs : Sim D R c pc regs) :
    Exists fun t => t <= 2 /\
      Sim D R (runM (rmTM D R) t c) (step D (Cfg.mk pc regs)).pc (step D (Cfg.mk pc regs)).regs := by
  have hlt := pc_lt D pc ins hpc
  have hr := hok pc ins hpc
  cases ins with
  | push r b =>
    have hst : step D (Cfg.mk pc regs) = Cfg.mk (pc + 1) (upd regs r (b :: regs r)) := by
      show Found.Pnp20.exec (Cfg.mk pc regs) (nthI D pc) = _
      rw [hpc]
      rfl
    rw [hst]
    exact ⟨1, Nat.le_succ 1, sim_push D R c pc r b regs hpc hr (c_bq D pc hlt) hs⟩
  | pop r e z o =>
    exact ⟨2, Nat.le_refl 2, sim_pop2 D R (stepM (rmTM D R) c) pc r e z o regs hpc hr (c_qq D pc hlt)
      (sim_pop1 D R c pc r e z o regs hpc hr (c_bq D pc hlt) hs)⟩
  | jmp l =>
    have hst : step D (Cfg.mk pc regs) = Cfg.mk l regs := by
      show Found.Pnp20.exec (Cfg.mk pc regs) (nthI D pc) = _
      rw [hpc]
      rfl
    rw [hst]
    exact ⟨1, Nat.le_succ 1, sim_jmp D R c pc l regs hpc (c_bq D pc hlt) hs⟩

/-- n register-machine steps inside D take at most 2 n Turing steps. -/
theorem sim_run (D : List Ins) (R : Nat) (hok : RegOK D R) :
    forall (n pc : Nat) (regs : Nat -> List Bool) (c : MC), Sim D R c pc regs ->
      Inside D n (Cfg.mk pc regs) ->
      Exists fun t => t <= 2 * n /\
        Sim D R (runM (rmTM D R) t c) (run D n (Cfg.mk pc regs)).pc (run D n (Cfg.mk pc regs)).regs
  | 0, _, _, _, hs, _ => ⟨0, Nat.le_refl 0, hs⟩
  | n + 1, pc, regs, c, hs, hin => by
    have ⟨ins, hpc⟩ := hin 0 (Nat.zero_lt_succ n)
    have ⟨t1, h1, s1⟩ := sim_one D R hok c pc regs ins hpc hs
    have hin' : Inside D n (Cfg.mk (step D (Cfg.mk pc regs)).pc (step D (Cfg.mk pc regs)).regs) :=
      fun m hm => hin (m + 1) (Nat.succ_lt_succ hm)
    have ⟨t2, h2, s2⟩ := sim_run D R hok n _ _ _ s1 hin'
    refine ⟨t1 + t2, ?_, ?_⟩
    · have h3 := Nat.add_le_add h1 h2
      rw [Nat.add_comm 2 (2 * n)] at h3
      exact h3
    · rw [run_add]
      exact s2

end Found.Pnp398

#print axioms Found.Pnp398.pc_lt
#print axioms Found.Pnp398.dbl_lt
#print axioms Found.Pnp398.c_bq
#print axioms Found.Pnp398.c_qq
#print axioms Found.Pnp398.sim_eqv
#print axioms Found.Pnp398.sim_one
#print axioms Found.Pnp398.sim_run
